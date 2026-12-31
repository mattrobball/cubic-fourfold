module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.branch_lift
public import TauCeti.RingTheory.Node.Basic

public section
open CategoryTheory AlgebraicGeometry TauCeti
namespace HodgeAtoms

/-- A vector in an étale node chart with fixed reduction and base map
is determined by its two coordinate derivatives. -/
theorem bigJFixed_branch_ext {R S B L : Type} [CommRing R] [CommRing S] [CommRing B]
    [Algebra R B] [AddCommGroup L] [Module S L] [Module (MulOpposite S) L] [IsCentralScalar S L]
    (x y : B) (hxy : x * y = algebraMap R B 0)
    (he : Etale (Spec.map (CommRingCat.ofHom (NodeAlgebra.lift (0 : R) x y hxy).toRingHom)))
    (ρ τ : B →+* TrivSqZeroExt S L) (hred : ∀ z, (ρ z).fst = (τ z).fst)
    (hbase : ∀ r, ρ (algebraMap R B r) = τ (algebraMap R B r))
    (hx : (ρ x).snd = (τ x).snd) (hy : (ρ y).snd = (τ y).snd) : ρ = τ := by
  let φ := NodeAlgebra.lift (0 : R) x y hxy
  have hc : ρ.comp φ.toRingHom = τ.comp φ.toRingHom := by
    apply NodeAlgebra.ringHom_ext
    · intro r
      simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        AlgHom.commutes] using hbase r
    · change ρ (φ _) = τ (φ _)
      rw [show φ (NodeAlgebra.coord 0 0) = x from NodeAlgebra.lift_coord_zero _ _ _ _]
      exact TrivSqZeroExt.ext (hred x) hx
    · change ρ (φ _) = τ (φ _)
      rw [show φ (NodeAlgebra.coord 0 1) = y from NodeAlgebra.lift_coord_one _ _ _ _]
      exact TrivSqZeroExt.ext (hred y) hy
  let π := (TrivSqZeroExt.fstHom S S L).toRingHom
  let g := Spec.map (CommRingCat.ofHom φ.toRingHom)
  let _ : Etale g := he
  have hl := bigJFixed_branch_lift g (π.comp ρ) (Spec.map (CommRingCat.ofHom ρ) ≫ g)
    (by rw [← Category.assoc, ← Spec.map_comp]; rfl)
  refine hl.unique ⟨fun _ => rfl, rfl⟩ ⟨fun z => (hred z).symm, ?_⟩
  unfold g
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun f => Spec.map (CommRingCat.ofHom f)) hc.symm

end HodgeAtoms
