module

public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_square.cotangent
import HodgeAtoms.Nodes.Concepts.relative_dm_cotangent_change_base_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.cotangent_descent_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.triangle_expand
public import HodgeAtoms.Nodes.Concepts.virtual_class_equivalence_transport.descent_change_presentation
public section
open CategoryTheory CategoryTheory.Bicategory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" => StackInGroupoids.toSchPseudofunctor

/-- The pulled first arrow commutes with the evaluated differential
after changing the target presentation of the ambient cotangent. -/
theorem bigJFixed_ambient_first {M Q B : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hQ : IsDeligneMumford Q) (hB : IsAlgebraicStack B)
    {g : St M ⟶ St B} {a : St M ⟶ St M} {τ : St Q ⟶ St M}
    (b : τ ≫ a ≅ τ) (c : a ≫ g ≅ g ≫ 𝟙 _)
    (A A' : RelativeDmCotangentPresentation g)
    {T T' : DerivedCategory (DifferentialStackModules M)}
    (f : T ⟶ A.cotangentObject hM hB) (f' : T' ⟶ A'.cotangentObject hM hB)
    (z : (dmStackDerivedPullback a hM hM).obj T ⟶ T')
    (h : z ≫ f' = (dmStackDerivedPullback a hM hM).map f ≫
      (RelativeDmCotangentDescent hM hM hB hB g g a (𝟙 _) c A A').val) :
    let H := dmStackDerivedPullback τ hM hQ
    let I := dmEtaleDerivedTriangleComparison a τ τ b hM hM hQ
    let K := A.cotangentObject hM hB
    let d := I.inv.app K ≫ H.map (RelativeDmCotangentDescent hM hM hB hB g g a (𝟙 _) c A A).val
    (I.inv.app T ≫ H.map z) ≫ H.map f' =
      H.map f ≫ d ≫ H.map (dmCotangentIdentitySquareIso hM hB g A A').hom := by
  intro H I K d
  have he := relativeDmCotangentDescent_comp_identitySquareIso hM hM hB hB g g a (𝟙 _) c A A A'
  unfold d
  rw [Category.assoc,← H.map_comp,h,← he,H.map_comp,H.map_comp,Category.assoc,
    ← Category.assoc (H.map f)]
  erw [I.inv.naturality f, Category.assoc]
  rfl

/-- The evaluated differential of the identity lift is the identity. -/
theorem bigJFixed_ambient_unit {M Q B : StackInGroupoids.{0}}
    (hM : IsDeligneMumford M) (hQ : IsDeligneMumford Q) (hB : IsAlgebraicStack B)
    {g : St M ⟶ St B} (τ : St Q ⟶ St M) (A : RelativeDmCotangentPresentation g) :
    let H := dmStackDerivedPullback τ hM hQ
    let I := dmEtaleDerivedTriangleComparison (Pseudofunctor.StrongTrans.id (St M)) τ τ (ρ_ τ) hM hM hQ
    let K := A.cotangentObject hM hB
    let e := (λ_ g) ≪≫ (ρ_ g).symm
    I.inv.app K ≫ H.map (RelativeDmCotangentDescent hM hM hB hB g g (𝟙 _) (𝟙 _) e A A).val =
      𝟙 _ := by
  intro H I K e
  have hi := (relativeDmCotangent_pasting hM hM hM hB hB hB (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _) e e A A A).1
  have hc : I.hom.app K = H.map ((dmDerivedPullbackIdentityIso M hM).hom.app K) := by
    unfold I
    rw [dmEtaleDerivedTriangleComparison_eq]
    simp only [dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2,
      Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
    erw [dmEtaleDerivedPullbackRightUnit hM hQ τ]
    simp only [Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
      Functor.whiskerRight_app, Functor.leftUnitor_hom_app]
    erw [Iso.inv_hom_id_app_assoc,Category.comp_id]
  rw [hi,← hc,Iso.inv_hom_id_app]

end HodgeAtoms.Stack
