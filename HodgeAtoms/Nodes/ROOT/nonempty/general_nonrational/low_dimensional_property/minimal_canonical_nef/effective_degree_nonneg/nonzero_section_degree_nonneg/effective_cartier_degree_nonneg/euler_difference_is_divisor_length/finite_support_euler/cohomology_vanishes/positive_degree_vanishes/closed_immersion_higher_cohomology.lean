module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes.closed_support_cohomology.closed_pushforward_cohomology

public section

open CategoryTheory AlgebraicGeometry SheafOfModules

universe u

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.finite_support_euler.cohomology_vanishes.positive_degree_vanishes.closed_immersion_higher_cohomology"]
theorem HodgeAtoms.closed_immersion_higher_cohomology
    {X Z : Scheme.{u}} [IsAffine Z] (i : Z ⟶ X) [IsClosedImmersion i]
    (G : Z.Modules) [G.IsQuasicoherent] :
    ∀ j : ℕ, 1 ≤ j →
      letI : AddCommGroup
          (CategoryTheory.Sheaf.H.{u}
            ((SheafOfModules.toSheaf Z.ringCatSheaf).obj G) j) :=
        Abelian.Ext.instAddCommGroup
      letI : AddCommGroup
          (CategoryTheory.Sheaf.H.{u}
            ((SheafOfModules.toSheaf X.ringCatSheaf).obj
              ((Scheme.Modules.pushforward i).obj G)) j) :=
        Abelian.Ext.instAddCommGroup
      Nonempty
        (CategoryTheory.Sheaf.H.{u}
            ((SheafOfModules.toSheaf Z.ringCatSheaf).obj G) j ≃+
          CategoryTheory.Sheaf.H.{u}
            ((SheafOfModules.toSheaf X.ringCatSheaf).obj
              ((Scheme.Modules.pushforward i).obj G)) j) := by
  intro j _
  let Y : Set X.carrier := Set.range i.base
  have hY : IsClosed Y := i.isClosedEmbedding.isClosed_range
  let eTop : TopCat.of Z.carrier ≅ TopCat.of Y :=
    TopCat.isoOfHomeo i.isClosedEmbedding.toHomeomorph
  let inc : TopCat.of Y ⟶ X.carrier :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have factor : eTop.hom ≫ inc = i.base := by
    ext z
    rfl
  let S : (TopCat.of Z.carrier).Sheaf AddCommGrpCat.{u} :=
    (SheafOfModules.toSheaf Z.ringCatSheaf).obj G
  let R := TopCat.Sheaf.pushforward AddCommGrpCat.{u} eTop.hom
  let Rinv := TopCat.Sheaf.pushforward AddCommGrpCat.{u} eTop.inv
  let F := R.obj S
  have module_pushforward :
      (SheafOfModules.toSheaf X.ringCatSheaf).obj
          ((Scheme.Modules.pushforward i).obj G) =
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i.base).obj S := rfl
  have pushforward_comp :
      (TopCat.Sheaf.pushforward AddCommGrpCat.{u} i.base).obj S =
        (TopCat.Sheaf.pushforward AddCommGrpCat.{u} inc).obj F := by
    rw [← factor]
    rfl
  have : Functor.IsContinuous (TopologicalSpace.Opens.map eTop.hom)
      (_root_.Opens.grothendieckTopology Y)
      (_root_.Opens.grothendieckTopology Z.carrier) := by
    apply Functor.isContinuous_of_coverPreserving
    · exact compatiblePreserving_opens_map eTop.hom
    · exact coverPreserving_opens_map eTop.hom
  have : Functor.IsContinuous (TopologicalSpace.Opens.map eTop.inv)
      (_root_.Opens.grothendieckTopology Z.carrier)
      (_root_.Opens.grothendieckTopology Y) := by
    apply Functor.isContinuous_of_coverPreserving
    · exact compatiblePreserving_opens_map eTop.inv
    · exact coverPreserving_opens_map eTop.inv
  have opens_Z : TopologicalSpace.Opens.map eTop.inv ⋙
      TopologicalSpace.Opens.map eTop.hom = 𝟭 (TopologicalSpace.Opens Z.carrier) := by
    rw [← TopologicalSpace.Opens.map_comp_eq, eTop.hom_inv_id,
      TopologicalSpace.Opens.map_id_eq]
  have opens_Y : TopologicalSpace.Opens.map eTop.hom ⋙
      TopologicalSpace.Opens.map eTop.inv = 𝟭 (TopologicalSpace.Opens Y) := by
    rw [← TopologicalSpace.Opens.map_comp_eq, eTop.inv_hom_id,
      TopologicalSpace.Opens.map_id_eq]
  have inverse_Z : R ⋙ Rinv ≅ 𝟭 _ := by
    dsimp [R, Rinv, TopCat.Sheaf.pushforward]
    exact Functor.sheafPushforwardContinuousComp
      (TopologicalSpace.Opens.map eTop.inv) (TopologicalSpace.Opens.map eTop.hom)
      AddCommGrpCat.{u} _ _ _ ≪≫
      (Functor.sheafPushforwardContinuousIso (eqToIso opens_Z.symm)
        AddCommGrpCat.{u} _ _).symm ≪≫ Functor.sheafPushforwardContinuousId _ _
  have inverse_Y : Rinv ⋙ R ≅ 𝟭 _ := by
    dsimp [R, Rinv, TopCat.Sheaf.pushforward]
    exact Functor.sheafPushforwardContinuousComp
      (TopologicalSpace.Opens.map eTop.hom) (TopologicalSpace.Opens.map eTop.inv)
      AddCommGrpCat.{u} _ _ _ ≪≫
      (Functor.sheafPushforwardContinuousIso (eqToIso opens_Y.symm)
        AddCommGrpCat.{u} _ _).symm ≪≫ Functor.sheafPushforwardContinuousId _ _
  have : R.IsEquivalence := Functor.IsEquivalence.mk' Rinv inverse_Z.symm inverse_Y
  let L := TopCat.Sheaf.pullback AddCommGrpCat.{u} eTop.hom
  let adj : L ⊣ R := TopCat.Sheaf.pullbackPushforwardAdjunction AddCommGrpCat.{u} eTop.hom
  have : L.IsEquivalence := adj.isEquivalence_left_of_isEquivalence_right
  have : R.Additive := ⟨by intros; rfl⟩
  have : L.Additive := adj.left_adjoint_additive
  have : CategoryTheory.Limits.PreservesFiniteLimits L := inferInstance
  have : CategoryTheory.Limits.PreservesFiniteColimits L := inferInstance
  have : CategoryTheory.Limits.PreservesFiniteLimits R := inferInstance
  have : CategoryTheory.Limits.PreservesFiniteColimits R := inferInstance
  let ZY := (constantSheaf (_root_.Opens.grothendieckTopology Y)
    AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))
  let ZZ := (constantSheaf (_root_.Opens.grothendieckTopology Z.carrier)
    AddCommGrpCat.{u}).obj (AddCommGrpCat.of (ULift.{u} ℤ))
  have constant_adj : constantSheaf (_root_.Opens.grothendieckTopology Y)
      AddCommGrpCat.{u} ⋙ L ⊣
      (sheafSections (_root_.Opens.grothendieckTopology Z.carrier)
        AddCommGrpCat.{u}).obj (Opposite.op (⊤ : TopologicalSpace.Opens Z.carrier)) :=
    (constantSheafAdj (_root_.Opens.grothendieckTopology Y)
      AddCommGrpCat.{u} (CategoryTheory.Limits.isTerminalTop :
        CategoryTheory.Limits.IsTerminal (⊤ : TopologicalSpace.Opens Y))).comp adj
  let constant_iso : L.obj ZY ≅ ZZ :=
    (constant_adj.leftAdjointUniq
      (constantSheafAdj (_root_.Opens.grothendieckTopology Z.carrier)
        AddCommGrpCat.{u} (CategoryTheory.Limits.isTerminalTop :
          CategoryTheory.Limits.IsTerminal (⊤ : TopologicalSpace.Opens Z.carrier)))).app
      (AddCommGrpCat.of (ULift.{u} ℤ))
  let : AddCommGroup (Abelian.Ext.{u} (L.obj ZY) S j) := Abelian.Ext.instAddCommGroup
  let : AddCommGroup (Abelian.Ext.{u} ZZ S j) := Abelian.Ext.instAddCommGroup
  let : AddCommGroup (Abelian.Ext.{u} ZY F j) := Abelian.Ext.instAddCommGroup
  let transport_constant : Abelian.Ext.{u} (L.obj ZY) S j ≃+
      Abelian.Ext.{u} ZZ S j :=
    Iso.addCommGroupIsoToAddEquiv
      (((Abelian.extFunctor (C := (TopCat.of Z.carrier).Sheaf AddCommGrpCat.{u}) j).mapIso
        constant_iso.symm.op).app S)
  let transport_adj : Abelian.Ext.{u} (L.obj ZY) S j ≃+
      Abelian.Ext.{u} ZY F j := adj.extEquiv
  let : AddCommGroup (CategoryTheory.Sheaf.H.{u}
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{u} inc).obj F) j) :=
    Abelian.Ext.instAddCommGroup
  obtain ⟨closed_comparison⟩ := HodgeAtoms.closed_pushforward_cohomology Y hY F j
  rw [module_pushforward, pushforward_comp]
  exact ⟨transport_constant.symm.trans (transport_adj.trans closed_comparison.symm)⟩

#print HodgeAtoms.closed_immersion_higher_cohomology
#print axioms HodgeAtoms.closed_immersion_higher_cohomology
