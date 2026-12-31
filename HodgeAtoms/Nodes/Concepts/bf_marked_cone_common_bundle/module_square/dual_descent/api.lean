module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.base_change_natural.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.dual_evaluation.base_change_natural.exists_iso.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_gamma
public section
open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalClosed Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false
namespace HodgeAtoms.Stack
universe w

/-- Descent may be applied before the signed slice calculation. The
change of closed structure then occurs only at the global object. -/
theorem markedDualDescent
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    (U : C) (V : D)
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(J.over U).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [(K.over V).HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (J.over U) AddCommGrpCat.{w}] [(J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify (K.over V) AddCommGrpCat.{w}] [(K.over V).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U)))]
    [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V)))]
    (v : Sheaf.RingedToposMorphism R T)
    (rEt : Sheaf.RingedToposMorphism R (R.over U))
    (rFl : Sheaf.RingedToposMorphism T (T.over V))
    (vSlice : Sheaf.RingedToposMorphism (R.over U) (T.over V))
    (square : Sheaf.RingedToposMorphism.Iso
      (Sheaf.RingedToposMorphism.comp rEt vSlice) (Sheaf.RingedToposMorphism.comp v rFl))
    (restrictionEt : Sheaf.modulePullback R (R.over U) rEt ≅
      SheafOfModules.overFunctor (ringCatSheaf R) U)
    (restrictionFl : Sheaf.modulePullback T (T.over V) rFl ≅
      SheafOfModules.overFunctor (ringCatSheaf T) V)
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U)]
    [(SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).Additive]
    [PreservesFiniteLimits (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V)]
    [PreservesFiniteColimits (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V)]
    [(SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).Additive]
    {L L' : DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R))} (d : L' ⟶ L) :
    letI := derived_monoidal_structure T
    letI := derived_monoidal_structure (T.over V)
    letI := (derivedSheafMonoidalClosed T).some
    letI := (derivedSheafMonoidalClosed (T.over V)).some
    let Dglobal : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf R)))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf T)) :=
      (Sheaf.ringedToposTotalLeftPullback R T v).op ⋙ (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let Dslice : (DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (R.over U))))ᵒᵖ ⥤
        DerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf (T.over V))) :=
      (Sheaf.ringedToposTotalLeftPullback (R.over U) (T.over V) vSlice).op ⋙
        (MonoidalClosed.internalHom.flip).obj (𝟙_ _)
    let restrictEt := (SheafOfModules.overFunctor.{w} (ringCatSheaf R) U).mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf R))
      (C₂ := SheafOfModules.{w} (ringCatSheaf (R.over U)))
    let restrictFl := (SheafOfModules.overFunctor.{w} (ringCatSheaf T) V).mapDerivedCategory
      (C₁ := SheafOfModules.{w} (ringCatSheaf T))
      (C₂ := SheafOfModules.{w} (ringCatSheaf (T.over V)))
    let F := Sheaf.ringedToposTotalLeftPullback R T v
    let c := derivedSheafMonoidalClosedData T
    let c' := (derivedSheafMonoidalClosed T).some
    let j := monoidalClosedIhomFlipUnitIsoChange c c'
    let D := (@MonoidalClosed.internalHom _ _ _ c).flip.obj (𝟙_ _)
    ∀ (r : Dslice.obj (op (restrictEt.obj L)) ≅ restrictFl.obj (Dglobal.obj (op L))),
      isDerivedDualBaseChangeIso U V R T v rEt rFl vSlice square restrictionEt restrictionFl L r →
      ∃ r' : Dslice.obj (op (restrictEt.obj L')) ≅ restrictFl.obj (Dglobal.obj (op L')),
        isDerivedDualBaseChangeIso U V R T v rEt rFl vSlice square restrictionEt restrictionFl L' r' ∧
        r.hom ≫ restrictFl.map (j.inv.app (op (F.obj L)) ≫ D.map (F.map d).op) =
          Dslice.map (restrictEt.map d).op ≫ r'.hom ≫ restrictFl.map (j.inv.app (op (F.obj L'))) := by
  intro Dglobal Dslice restrictEt restrictFl F c c' j D r hr
  obtain ⟨r', hr'⟩ := isDerivedDualBaseChangeIso_exists U V R T v rEt rFl vSlice
    square restrictionEt restrictionFl L' r hr
  refine ⟨r',hr',?_⟩
  have hn := isDerivedDualBaseChangeIso_naturality U V R T v rEt rFl vSlice square
    restrictionEt restrictionFl d r hr r' hr'
  have hj : j.inv.app (op (F.obj L)) ≫ D.map (F.map d).op =
      Dglobal.map d.op ≫ j.inv.app (op (F.obj L')) := (j.inv.naturality (F.map d).op).symm
  rw [hj, restrictFl.map_comp, ← Category.assoc, ← hn, Category.assoc]

end HodgeAtoms.Stack
