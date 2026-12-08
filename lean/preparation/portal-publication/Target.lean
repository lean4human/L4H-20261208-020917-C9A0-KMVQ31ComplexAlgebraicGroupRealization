import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.DualNumber
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

/- Definitions adapted from trureturing,
   D5/S3/QuadraticForms/EvolutionAlgebras/EvolutionAutomorphismTangentBridge.lean
   and DerivationAnnihilatorObstruction.lean at
   5946c2135a8058501e3e5253290a7f766ae1443c (Apache-2.0).
   Renamed and extracted as independent target definitions. -/

open TensorProduct

/-- A bilinear multiplication is an evolution product if it is commutative and admits
a natural basis whose distinct vectors multiply to zero. -/
def kmvq31IsEvolutionAlgebra {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (μ : V →ₗ[k] V →ₗ[k] V) : Prop :=
  (∀ x y, μ x y = μ y x) ∧
    ∃ (ι : Type) (b : Module.Basis ι k V), ∀ i j, i ≠ j → μ (b i) (b j) = 0

/-- The full automorphism group of a bilinear multiplication; no unit or associativity is imposed. -/
def kmvq31Automorphisms {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    (μ : V →ₗ[R] V →ₗ[R] V) : Subgroup (V ≃ₗ[R] V) where
  carrier := {g | ∀ x y, g (μ x y) = μ (g x) (g y)}
  one_mem' := by intro x y; rfl
  mul_mem' := by
    intro g h hg hh x y
    change g (h (μ x y)) = μ (g (h x)) (g (h y))
    rw [hh, hg]
  inv_mem' := by
    intro g hg x y
    apply g.injective
    simpa using (hg (g.symm x) (g.symm y)).symm

/-- Affine coordinates on GL_d: matrix entries and the inverse determinant. -/
def kmvq31GLCoordinates {d : ℕ} {R : Type} [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin d) R) : (Fin d × Fin d) ⊕ Unit → R
  | Sum.inl ij => (g : Matrix (Fin d) (Fin d) R) ij.1 ij.2
  | Sum.inr _ => ((Matrix.GeneralLinearGroup.det g)⁻¹ : Rˣ)

/-- A closed matrix group, specified directly on commutative coefficient algebras.
The equations define a closed subgroup of GL_d. Over characteristic zero this is a linear
algebraic group as well as an affine group scheme. No general group-scheme API is assumed. -/
structure KMVQ31LinearAlgebraicGroup (k : Type) [Field k] where
  degree : ℕ
  equations : Set (MvPolynomial ((Fin degree × Fin degree) ⊕ Unit) k)
  points : (R : Type) → [CommRing R] → [Algebra k R] →
    Subgroup (Matrix.GeneralLinearGroup (Fin degree) R)
  zero_locus : ∀ (R : Type) [CommRing R] [Algebra k R]
    (g : Matrix.GeneralLinearGroup (Fin degree) R),
    g ∈ points R ↔ ∀ p ∈ equations,
      MvPolynomial.eval₂ (algebraMap k R) (kmvq31GLCoordinates g) p = 0
  mapMem : ∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) (g : Matrix.GeneralLinearGroup (Fin degree) R),
    g ∈ points R → Matrix.GeneralLinearGroup.map f.toRingHom g ∈ points S

/-- Isomorphism of the full group-valued functors, including naturality for every k-algebra map.
The image automorphisms commute with scalar extension, not merely with field-valued points. -/
structure KMVQ31Realizes {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (G : KMVQ31LinearAlgebraicGroup k) (μ : V →ₗ[k] V →ₗ[k] V) where
  equiv : (R : Type) → [CommRing R] → [Algebra k R] → G.points R ≃* (kmvq31Automorphisms (LinearMap.BilinMap.baseChange R μ))
  naturality : ∀ (R S : Type) [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (f : R →ₐ[k] S) (g : G.points R) (x : R ⊗[k] V),
    (TensorProduct.map f.toLinearMap LinearMap.id) ((equiv R g).val x) =
      (equiv S ⟨Matrix.GeneralLinearGroup.map f.toRingHom g.val,
        G.mapMem R S f g.val g.property⟩).val ((TensorProduct.map f.toLinearMap LinearMap.id) x)


/-- Question 31, the algebraic-group and group-scheme interrogatives over ℂ.
Allow every finite dimension and all evolution products. -/
def wishpool_target_prop : Prop :=
  ∀ (G : KMVQ31LinearAlgebraicGroup ℂ),
    ∃ (d : ℕ) (μ : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)),
      kmvq31IsEvolutionAlgebra μ ∧ Nonempty (KMVQ31Realizes G μ)
