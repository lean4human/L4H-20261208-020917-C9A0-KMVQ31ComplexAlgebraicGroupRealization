-- trureturing-ref: 5946c2135a8058501e3e5253290a7f766ae1443c
import Target
import D5.S3.QuadraticForms.EvolutionAlgebras.AlgebraicGroupRealizationRefutation

open D5.S3.QuadraticForms.EvolutionAlgebras

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply AlgebraicGroupRealizationRefutation.result
  intro G
  let G' : KMVQ31LinearAlgebraicGroup ℂ :=
    { degree := G.degree
      equations := G.equations
      points := G.points
      zero_locus := G.zero_locus
      mapMem := G.mapMem }
  obtain ⟨d, μ, hE, ⟨e⟩⟩ := h G'
  exact ⟨d, μ, hE, ⟨{ equiv := e.equiv, naturality := e.naturality }⟩⟩
