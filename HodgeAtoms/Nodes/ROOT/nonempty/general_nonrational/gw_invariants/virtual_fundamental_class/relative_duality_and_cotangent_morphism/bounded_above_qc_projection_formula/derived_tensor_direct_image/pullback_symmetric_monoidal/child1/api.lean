module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle.module_pullback_comp_unit_bijective_of_factors
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child1

public section
open CategoryTheory Opposite
open TauCeti.SheafOfModules (ringCatSheaf)

namespace CategoryTheory.Sheaf
universe w
variable {C D : Type w} [Category.{w} C] [Category.{w} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}

attribute [local irreducible] SheafOfModules.pullback
omit [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- Transport of the target of the composite unit leaves the underlying map unchanged. -/
private theorem modulePullback_comparison_underlying (φ : RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    HEq (U.map ((modulePullbackDirectImageAdjunction R S φ).unit.app M))
      (U.map ((modulePullbackCompAdjunction R S φ).unit.app M)) := by
  intro U
  have hunit : (modulePullbackDirectImageAdjunction R S φ).unit.app M =
      modulePullbackDirectImageUnitApp R S φ M := by rfl
  rw [hunit, modulePullbackDirectImageUnitApp_eq, U.map_comp, eqToHom_map]
  exact comp_eqToHom_heq _ _

omit [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- On sheaves of types the composite unit factors through the geometric unit. -/
private theorem modulePullback_comp_unit_underlying (φ : RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let P := ringCatSheaf ((ringedInverseImage φ.geometric).obj R)
    let V := SheafOfModules.toSheaf P ⋙ sheafCompose K (forget AddCommGrpCat.{w})
    let u := (SheafOfModules.pullbackPushforwardAdjunction (modulePullbackRingMap φ)).unit.app
      ((moduleInverseImage φ.geometric R).obj M)
    HEq (U.map ((modulePullbackCompAdjunction R S φ).unit.app M))
      (φ.geometric.adj.unit.app (U.obj M) ≫ φ.geometric.R.map (V.map u)) := by
  intro U P V u
  let ψ : RingedToposMorphism R ((ringedInverseImage φ.geometric).obj R) :=
    ⟨φ.geometric, 𝟙 _⟩
  let G := moduleDirectImage ψ
  have hc := Adjunction.comp_unit_app (moduleInverseImageDirectImageAdjunction φ)
    (SheafOfModules.pullbackPushforwardAdjunction (modulePullbackRingMap φ)) M
  have hg {A D' : SheafOfModules.{w} P} (v : A ⟶ D') :
      U.map (G.map v) = φ.geometric.R.map (V.map v) := by
    ext X x
    exact moduleDirectImage_map_app ψ v X x
  have hi : U.map ((moduleInverseImageDirectImageAdjunction φ).unit.app M) =
      φ.geometric.adj.unit.app (U.obj M) := by rfl
  have h := (congrArg U.map hc).trans ((U.map_comp _ _).trans (congrArg₂ (· ≫ ·) hi (hg u)))
  exact heq_of_eq h

omit [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The unit on modules induces the geometric unit followed by the scalar-extension unit under direct image. -/
@[blueprint "CategoryTheory.Sheaf.modulePullback_unit_underlying"]
theorem modulePullback_unit_underlying (φ : RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf R)) :
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let P := ringCatSheaf ((ringedInverseImage φ.geometric).obj R)
    let V := SheafOfModules.toSheaf P ⋙ sheafCompose K (forget AddCommGrpCat.{w})
    let u := (SheafOfModules.pullbackPushforwardAdjunction (modulePullbackRingMap φ)).unit.app
      ((moduleInverseImage φ.geometric R).obj M)
    U.map ((modulePullbackDirectImageAdjunction R S φ).unit.app M) =
      φ.geometric.adj.unit.app (U.obj M) ≫ φ.geometric.R.map (V.map u) := by
  intro U P V u
  have h := (modulePullback_comparison_underlying φ M).trans
    (modulePullback_comp_unit_underlying φ M)
  exact eq_of_heq h

/-- Forgetting modules in the pullback adjunction amounts to first transposing
along extension of scalars and then along the geometric morphism. -/
theorem modulePullback_mate_underlying (φ : RingedToposMorphism R S)
    (M : SheafOfModules.{w} (ringCatSheaf R)) (N : SheafOfModules.{w} (ringCatSheaf S))
    (a : (modulePullback R S φ).obj M ⟶ N) :
    let U := SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{w})
    let P := ringCatSheaf ((ringedInverseImage φ.geometric).obj R)
    let V := SheafOfModules.toSheaf P ⋙ sheafCompose K (forget AddCommGrpCat.{w})
    let b := (SheafOfModules.pullbackPushforwardAdjunction (modulePullbackRingMap φ)).homEquiv
      ((moduleInverseImage φ.geometric R).obj M) N a
    U.map ((modulePullbackDirectImageAdjunction R S φ).homEquiv M N a) ≫
        (eqToIso (moduleDirectImage_comp_underlying φ)).hom.app N =
      φ.geometric.adj.homEquiv (U.obj M) _ (V.map b) := by
  intro U P V b
  let I := (moduleInverseImage φ.geometric R).obj M
  let B := SheafOfModules.pushforward (modulePullbackRingMap φ)
  let W := SheafOfModules.toSheaf (ringCatSheaf S) ⋙ sheafCompose K (forget AddCommGrpCat.{w})
  let u := (SheafOfModules.pullbackPushforwardAdjunction (modulePullbackRingMap φ)).unit.app I
  have hb : V.map b = V.map u ≫ W.map a := V.map_comp u (B.map a)
  have hu := modulePullback_unit_underlying φ M
  have ha {X Y : SheafOfModules.{w} (ringCatSheaf S)} (a : X ⟶ Y) :
      U.map ((moduleDirectImage φ).map a) = φ.geometric.R.map (W.map a) := by
    ext X x
    exact moduleDirectImage_map_app φ a X x
  have hid : (eqToIso (moduleDirectImage_comp_underlying φ)).hom.app N =
      𝟙 (φ.geometric.R.obj (W.obj N)) := by
    exact congrArg (fun t => t.hom.app N) (eqToIso_refl (moduleDirectImage_comp_underlying φ))
  refine Eq.trans ?_ (φ.geometric.adj.homEquiv_unit (U.obj M) _ (V.map b)).symm
  have ht := (U.map_comp ((modulePullbackDirectImageAdjunction R S φ).unit.app M)
    ((moduleDirectImage φ).map a)).trans (congrArg₂ (· ≫ ·) hu (ha a))
  refine (congrArg₂ (· ≫ ·) ht hid).trans ((Category.comp_id _).trans ?_)
  refine (Category.assoc _ _ _).trans ?_
  exact congrArg (φ.geometric.adj.unit.app (U.obj M) ≫ ·)
    ((φ.geometric.R.map_comp (V.map u) (W.map a)).symm.trans
      (congrArg φ.geometric.R.map hb.symm))

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify K AddCommGrpCat.{w}] [K.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- The pullback adjunction is independent of the proofs used for its sheafification instances. -/
theorem modulePullbackAdjunction_congr (φ : RingedToposMorphism R S)
    (a a' : J.HasSheafCompose (forget₂ CommRingCat RingCat.{w}))
    (b b' : K.HasSheafCompose (forget₂ CommRingCat RingCat.{w}))
    (c c' : HasWeakSheafify K AddCommGrpCat.{w})
    (d d' : K.WEqualsLocallyBijective AddCommGrpCat.{w}) :
    @modulePullbackDirectImageAdjunction _ _ _ _ J K a b c d R S φ =
      @modulePullbackDirectImageAdjunction _ _ _ _ J K a' b' c' d' R S φ := by rfl

end CategoryTheory.Sheaf
