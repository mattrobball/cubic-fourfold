module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_unit_app

@[expose] public section

open CategoryTheory
open TauCeti.SheafOfModules (ringCatSheaf)

universe w

namespace CategoryTheory.Sheaf

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- For a ringed-topos morphism φ, the unit components modulePullbackDirectImageUnitApp R S φ are natural with respect to morphisms of sheaves of R-modules. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1_pullback_unit_naturality"]
theorem modulePullbackDirectImageUnitNaturality
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify K AddCommGrpCat.{w}]
    [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w}) (S : Sheaf K CommRingCat.{w})
    (φ : RingedToposMorphism R S)
    {M N : SheafOfModules.{w} (ringCatSheaf R)} (f : M ⟶ N) :
    f ≫ modulePullbackDirectImageUnitApp R S φ N =
      modulePullbackDirectImageUnitApp R S φ M ≫
        (moduleDirectImage φ).map ((modulePullback R S φ).map f) := by
  have : (PresheafOfModules.pushforward.{w} (F := 𝟭 D)
      (modulePullbackRingMap φ).hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 D)
        (modulePullbackRingMap φ).hom)
  have : (SheafOfModules.pushforward.{w} (modulePullbackRingMap φ)).IsRightAdjoint :=
    (SheafOfModules.PullbackConstruction.adjunction.{w}
      (F := 𝟭 D) (J := K) (K := K) (modulePullbackRingMap φ)).isRightAdjoint
  let adj := (moduleInverseImageDirectImageAdjunction φ).comp
    (SheafOfModules.pullbackPushforwardAdjunction.{w} (modulePullbackRingMap φ))
  let G : SheafOfModules.{w} (ringCatSheaf S) ⥤ SheafOfModules.{w} (ringCatSheaf R) :=
    SheafOfModules.pushforward.{w} (modulePullbackRingMap φ) ⋙
      moduleDirectImage { geometric := φ.geometric, structureMap := 𝟙 _ }
  let UR := SheafOfModules.toSheaf (ringCatSheaf R) ⋙
    sheafCompose J (forget AddCommGrpCat.{w})
  let US := SheafOfModules.toSheaf (ringCatSheaf S) ⋙
    sheafCompose K (forget AddCommGrpCat.{w})
  let Umid := SheafOfModules.toSheaf
      (ringCatSheaf ((ringedInverseImage φ.geometric).obj R)) ⋙
    sheafCompose K (forget AddCommGrpCat.{w})
  have hD : moduleDirectImage φ ⋙ UR = US ⋙ φ.geometric.R := by
    unfold moduleDirectImage
    exact Functor.Faithful.div_comp _ _ _ _ _ _
  have hId : moduleDirectImage
      { geometric := φ.geometric, structureMap := 𝟙 ((ringedInverseImage φ.geometric).obj R) } ⋙ UR =
      Umid ⋙ φ.geometric.R := by
    unfold moduleDirectImage
    exact Functor.Faithful.div_comp _ _ _ _ _ _
  have hPush :
      SheafOfModules.pushforward.{w} (modulePullbackRingMap φ) ⋙ Umid = US := by
    refine Functor.ext (fun _ => rfl) (fun _ _ _ => ?_)
    simp only [Functor.comp_map]
    rfl
  have hGund : G ⋙ UR = moduleDirectImage φ ⋙ UR := by
    change SheafOfModules.pushforward.{w} (modulePullbackRingMap φ) ⋙
        (moduleDirectImage
          { geometric := φ.geometric, structureMap := 𝟙 ((ringedInverseImage φ.geometric).obj R) } ⋙
          UR) =
      moduleDirectImage φ ⋙ UR
    rw [hId]
    exact (Functor.assoc (SheafOfModules.pushforward.{w} (modulePullbackRingMap φ))
      Umid φ.geometric.R).symm.trans (by rw [hPush, ← hD])
  have hL :
      moduleInverseImage φ.geometric R ⋙
          SheafOfModules.pullback.{w} (F := 𝟭 D) (J := K) (K := K) (modulePullbackRingMap φ) =
        modulePullback R S φ := by
    unfold modulePullback modulePullbackRingMap
    rfl
  have hAll :
      (moduleInverseImage φ.geometric R ⋙
          SheafOfModules.pullback.{w} (F := 𝟭 D) (J := K) (K := K) (modulePullbackRingMap φ)) ⋙
        (G ⋙ UR) =
      modulePullback R S φ ⋙ (moduleDirectImage φ ⋙ UR) := by
    rw [hL, hGund]
  have hraw := adj.unit.naturality f
  rw [Functor.id_map, Functor.comp_map] at hraw
  simp only [modulePullbackDirectImageUnitApp]
  rw [← Category.assoc]
  rw [hraw]
  rw [Category.assoc, Category.assoc]
  refine congr_arg (fun t => adj.unit.app M ≫ t) ?_
  apply UR.map_injective
  rw [Functor.map_comp, Functor.map_comp]
  conv_lhs => arg 2; erw [eqToHom_map]
  conv_rhs => arg 1; erw [eqToHom_map]
  have hcong :
      UR.map ((SheafOfModules.pushforward.{w} (modulePullbackRingMap φ) ⋙
          moduleDirectImage { geometric := φ.geometric, structureMap := 𝟙 _ }).map
        ((moduleInverseImage φ.geometric R ⋙
          SheafOfModules.pullback.{w} (F := 𝟭 D) (J := K) (K := K) (modulePullbackRingMap φ)).map f)) =
      eqToHom (Functor.congr_obj hAll M) ≫
        UR.map ((moduleDirectImage φ).map ((modulePullback R S φ).map f)) ≫
        eqToHom (Functor.congr_obj hAll N).symm :=
    Functor.congr_hom hAll f
  have hobjM : Functor.congr_obj hAll M =
      congr_arg UR.obj (modulePullbackDirectImageComparisonObj φ ((modulePullback R S φ).obj M)) :=
    proof_irrel _ _
  have hobjN : Functor.congr_obj hAll N =
      congr_arg UR.obj (modulePullbackDirectImageComparisonObj φ ((modulePullback R S φ).obj N)) :=
    proof_irrel _ _
  rw [hobjM, hobjN] at hcong
  rw [hcong, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

end CategoryTheory.Sheaf
