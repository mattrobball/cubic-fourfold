module

public meta import HodgeAtoms.Blueprint.Attr
import Hironaka.Scheme.ProjectiveBundle.Proper
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_is_algebraic
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.stack_projective_bundle_chart_representation
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.precomp_equivalence
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleStack
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

@[expose] public section

namespace HodgeAtoms.Stack

/-- For any scheme `S`, Deligne-Mumford stack `Y` of finite type over `S`, natural number `r`,
and finite locally free `𝒪_Y`-module `F` of constant rank `r` (including `r = 0`), the projective
bundle `ℙ_Y(F)` is of finite type over `S`. -/
@[blueprint "def.locally_free_section_zero_substack.stack_projective_bundle_is_finite_type"]
theorem stackProjectiveBundle_isFiniteType
    {S : AlgebraicGeometry.Scheme.{u}} {Y : StackOver S}
    (hY : IsDeligneMumford Y.X)
    (hYft : dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (F : SheafOfModules.{u + 1} (structureSheaf Y.X.toSchPseudofunctor))
    {r : ℕ} (hF : EtaleModuleHasRank F r) :
    dmFiniteTypeProperStacks.IsFiniteTypeStack (stackProjectiveBundleStack Y hY F hF) := by
  open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry in
  open scoped Bicategory Pseudofunctor.StrongTrans in
  refine ⟨stackProjectiveBundle_isAlgebraicStack hY F hF, ?_⟩
  rcases hYft with ⟨_, A, hAqc, hAlft⟩
  have hAtlasPullback : ∀ {X : StackOver S} (f : StackOver.Hom X Y) {T : Scheme.{u}}
      (π : T ⟶ A.U) (R : SpaceRep f.left A.map) (e : R.space ≅ yoneda.obj T)
      (_hRe : R.toBase = e.hom ≫ yoneda.map π),
      IsProper π → X.HasFiniteTypeAtlas := by
    intro X f T π R e hRe hProper
    let : Category (ULift.{u + 1} (Discrete (T ⟶ T))) := CategoryTheory.uliftCategory _
    let : Category (ULift.{u + 1} (Discrete (T ⟶ A.U))) := CategoryTheory.uliftCategory _
    let : Category (ULift.{u + 1} (Discrete (A.U ⟶ A.U))) := CategoryTheory.uliftCategory _
    let : Category (ULift.{u + 1} (Discrete (R.space.obj (op T)))) := CategoryTheory.uliftCategory _
    have hGroup : IsGroupoidValued X.X.toSchPseudofunctor := fun V => X.X.isGroupoid V
    have hFirstSmooth := R.firstProjection_isRepresentableWith hGroup A.isSmooth
    have hFirstSurj := R.firstProjection_isRepresentableWith hGroup A.isSurjective
    let eStack : CategoryTheory.Bicategory.Equivalence
        (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)) (CategoryTheory.Pseudofunctor.ofPresheaf.{u + 1} R.space) :=
      CategoryTheory.Bicategory.Equivalence.mkOfAdjointifyCounit
        (f := ofPresheafHom e.symm.hom) (g := ofPresheafHom e.symm.inv)
        ((CategoryTheory.Pseudofunctor.ofPresheafMapId.{u + 1} (yoneda.obj T)).symm ≪≫
          eqToIso (congrArg ofPresheafHom e.symm.hom_inv_id.symm) ≪≫
          CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} e.symm.hom e.symm.inv)
        ((CategoryTheory.Pseudofunctor.ofPresheafMapComp.{u + 1} e.symm.inv e.symm.hom).symm ≪≫
          eqToIso (congrArg ofPresheafHom e.symm.inv_hom_id) ≪≫
          CategoryTheory.Pseudofunctor.ofPresheafMapId.{u + 1} R.space)
    let p := eStack.hom.vcomp
      (R.bicategoricalEquivalence.hom.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left A.map))
    have hpSmooth : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Smooth) p :=
      IsRepresentableWith.comp_equivalence eStack hFirstSmooth
    have hpSurj : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Surjective) p :=
      IsRepresentableWith.comp_equivalence eStack hFirstSurj
    let A' : SmoothAtlas X.X.toSchPseudofunctor := ⟨T, p, hpSmooth, hpSurj⟩
    have hStrEq : X.atlasStr A' = π ≫ Y.atlasStr A := by
      let r : R.space.obj (op T) := e.inv.app (op T) (𝟙 T)
      let c := (R.equiv (op T)).obj
        (show ULift.{u + 1} (Discrete (R.space.obj (op T))) from ⟨⟨r⟩⟩)
      have hcsnd : pt (yoneda.obj A.U) c.snd = π := by
        have h1 : pt (yoneda.obj A.U) c.snd = R.toBase.app (op T) r := rfl
        rw [h1, hRe]
        change (e.inv ≫ e.hom ≫ yoneda.map π).app (op T) (𝟙 T) = π
        rw [Iso.inv_hom_id_assoc]
        change 𝟙 T ≫ π = π
        exact Category.id_comp _
      have hcsnd_eq : c.snd =
          (show (schemeStack A.U).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨π⟩⟩) :=
        pt_injective (P := yoneda.obj A.U) hcsnd
      have hpObj : (p.app (.mk (op T))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩) = c.fst := by
        change (R.bicategoricalEquivalence.hom.app (.mk (op T)) ≫
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} f.left A.map).app (.mk (op T))).toFunctor.obj
            ((eStack.hom.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) = c.fst
        have heStack : eStack.hom =
            ofPresheafHom e.symm.hom := rfl
        rw [heStack]
        rfl
      have hnatA :
          (A.map.app (.mk (op T))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨π⟩⟩) ≅
          (Y.X.toSchPseudofunctor.map π.op.toLoc).toFunctor.obj
            ((A.map.app (.mk (op A.U))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)) :=
        (A.map.app (.mk (op T))).toFunctor.mapIso
          (eqToIso (congrArg (fun m : T ⟶ A.U =>
            (show ULift.{u + 1} (Discrete (T ⟶ A.U)) from ⟨⟨m⟩⟩))
            (Category.comp_id π).symm)) ≪≫
        (Cat.Hom.toNatIso (A.map.naturality π.op.toLoc)).app
          (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)
      have hPtoY :
          (f.left.app (.mk (op T))).toFunctor.obj
            ((p.app (.mk (op T))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)) ≅
          (Y.X.toSchPseudofunctor.map π.op.toLoc).toFunctor.obj
            ((A.map.app (.mk (op A.U))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩)) :=
        (f.left.app (.mk (op T))).toFunctor.mapIso (eqToIso hpObj) ≪≫
        c.iso ≪≫ (A.map.app (.mk (op T))).toFunctor.mapIso (eqToIso hcsnd_eq) ≪≫ hnatA
      have hBaseIso :=
        (Y.toBase.app (.mk (op T))).toFunctor.mapIso hPtoY ≪≫
        (Cat.Hom.toNatIso (Y.toBase.naturality π.op.toLoc)).app
          ((A.map.app (.mk (op A.U))).toFunctor.obj
            (show ULift.{u + 1} (Discrete (A.U ⟶ A.U)) from ⟨⟨𝟙 A.U⟩⟩))
      calc X.atlasStr A'
          = Y.str ((f.left.app (.mk (op T))).toFunctor.obj
              ((p.app (.mk (op T))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩))) :=
            (f.str_app T _).symm
        _ = π ≫ Y.atlasStr A :=
            (hom_eq (yoneda.obj S) hBaseIso.hom).trans (pt_map (yoneda.obj S) π _)
    refine ⟨A', ?_, ?_⟩
    · rw [hStrEq]
      have : QuasiCompact π := inferInstance
      have : QuasiCompact (Y.atlasStr A) := hAqc
      infer_instance
    · rw [hStrEq]
      have : LocallyOfFiniteType π := inferInstance
      have : LocallyOfFiniteType (Y.atlasStr A) := hAlft
      infer_instance
  obtain ⟨R, e, hRe⟩ := stackProjectiveBundle_chart Y hY F hF A.map
  let M := (projectiveBundleTestModule hY F hF A.map).dual
  let D : SheafOfModules A.U.ringCatSheaf := M.obj
  have : D.IsLocallyFree := M.property.1
  have : D.IsFinitePresentation := M.property.2
  let : M.obj.IsQuasicoherent := inferInstanceAs D.IsQuasicoherent
  let : SheafOfModules.IsFiniteType.{u} M.obj := inferInstanceAs D.IsFiniteType
  exact hAtlasPullback (stackProjectiveBundleProj Y hY F hF) M.obj.projectiveBundleπ R e hRe
    (Scheme.Modules.isProper_projectiveBundleπ M.obj)

end HodgeAtoms.Stack
