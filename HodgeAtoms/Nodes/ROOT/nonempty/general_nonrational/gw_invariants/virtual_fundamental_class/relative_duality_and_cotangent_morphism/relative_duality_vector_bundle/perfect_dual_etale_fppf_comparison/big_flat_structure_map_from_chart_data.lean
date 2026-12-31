module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.big_flat_structure_sheaf_as_small
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.scheme_chart_to_big_flat

import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_chart_cover_dense
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.slice_extension_total_comparison_projection
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_inverse_direct_adjunction
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- The structure map is the adjunct, along the ringed inverse/direct image adjunction, of the
chartwise evaluation of a global function at the identity section of the stored chart,
transported by the supplied ring comparison. -/
@[no_expose]
noncomputable def bigFlatStructureMapFromChartDataPack
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    (_hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) :
    let X := sliceExtension F
    let J := etaleTopology X
    let R := structureSheafCommRing X
    let Rfl := site.structureSheafAsSmall.{0, 1, 1}
    let K := (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
      site.siteTopology
    let p := inducedFunctor (fun A : SchemeChartEtaleObjectData X => A.object)
    let q := schemeChartToBigFlat F ⋙
      (AsSmall.up : Pseudofunctor.CoGrothendieck F ⥤ AsSmall.{1} _)
    ∀ (g : GeometricMorphism J K)
      (_d : g.R ⋙ sheafToPresheaf J (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj p.op ≅
        sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
      (r : Sheaf.ringedDirectImage g ⋙ sheafToPresheaf J CommRingCat.{1} ⋙
            (Functor.whiskeringLeft _ _ _).obj p.op ≅
          sheafToPresheaf K CommRingCat.{1} ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
      (_hΓ : ∀ (A : SchemeChartEtaleObjectData X),
        Rfl.obj.obj (op (q.obj A)) =
          CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op A.U)))),
      {sm : (Sheaf.ringedInverseImage g).obj R ⟶ Rfl //
        let β := (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv R Rfl sm
        let η := (sheafificationAdjunction J CommRingCat.{1}).unit.app (structurePresheaf X)
        ∀ (A : SchemeChartEtaleObjectData X) (s : globalFunctions A.object.V.obj),
          (eqToHom (_hΓ A))
            ((r.hom.app Rfl).app (op A) (β.hom.app (op A.object) (η.app (op A.object) s))) =
          ULift.up (s.1 (Functor.elementsMk A.object.V.obj (op A.U)
            (A.chart.inv.hom.app (op A.U) (𝟙 A.U)))) } := by
  intro X J R Rfl K p q g _ r hΓ
  let A := Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g
  let B := sheafificationAdjunction J CommRingCat.{1}
  let P := structurePresheaf X
  let D := (Sheaf.ringedDirectImage g).obj Rfl
  have : p.IsCoverDense J := schemeChart_coverDense X
  have : p.IsLocallyFull J := by
    dsimp only [p]
    infer_instance
  let Q := schemeChartToBigFlatPrefunctor X
  let T := q ⋙ (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _) ⋙ totalProj F
  let projection := sliceExtensionTotalComparisonProjection F
  let e (C : SchemeChartEtaleObjectData X) : T.obj C ≅ C.U :=
    projection.app (Q.obj C)
  -- The projection iso identifies the total-site bases with the stored chart schemes.
  let U := T.copyObj (fun C => C.U) e
  have hMap {C E : SchemeChartEtaleObjectData X}
      (f : InducedCategory.Hom (F := fun Z : SchemeChartEtaleObjectData X => Z.object) C E) :
      U.map f = (Q.map f).base := by
    have h := projection.hom.naturality (Q.map f)
    change T.map f ≫ (e E).hom = (e C).hom ≫ (Q.map f).base at h
    change (e C).inv ≫ T.map f ≫ (e E).hom = _
    rw [h, Iso.inv_hom_id_assoc]
  -- This is the value functor of `commRingSheafUniverseLift`.
  let L : CommRingCat.{0} ⥤ CommRingCat.{1} :=
    { obj := fun B => CommRingCat.of (ULift.{1} B)
      map := fun f => CommRingCat.ofHom
        (ULift.ringEquiv.symm.toRingHom.comp (f.hom.comp ULift.ringEquiv.toRingHom)) }
  have hRing : T.op ⋙ Scheme.Γ ⋙ L = q.op ⋙ Rfl.obj := by
    exact congrArg (fun O => q.op ⋙ AsSmall.down.op ⋙ O ⋙ L) site.carrierSheaf_eq.symm
  let τ : U.op ⋙ Scheme.Γ ⋙ L ⟶ q.op ⋙ Rfl.obj :=
    Functor.whiskerRight (NatIso.op (T.isoCopyObj (fun C => C.U) e)).hom (Scheme.Γ ⋙ L) ≫ eqToHom hRing
  let z (C : SchemeChartEtaleObjectData X) :=
    C.chart.inv.hom.app (op C.U) (𝟙 C.U)
  let eval₀ : p.op ⋙ P ⟶ U.op ⋙ Scheme.Γ ⋙ L :=
    { app := fun C => CommRingCat.ofHom
        { toFun := fun s => ULift.up (s.1 (Functor.elementsMk _ _ (z C.unop)))
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      naturality := by
        intro C E f
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro s
        let k : E.unop.U ⟶ C.unop.U := (Q.map f.unop).base
        let φ := f.unop.hom.φ
        have hk : AlgSpace.ofScheme.map k = E.unop.chart.inv ≫ φ ≫ C.unop.chart.hom :=
          AlgSpace.ofScheme.map_preimage _
        have hChart : E.unop.chart.inv ≫ φ = AlgSpace.ofScheme.map k ≫ C.unop.chart.inv := by
          rw [hk]
          simp
        have hz : φ.hom.app (op E.unop.U) (z E.unop) =
            C.unop.object.V.obj.map k.op (z C.unop) := by
          calc
            _ = C.unop.chart.inv.hom.app (op E.unop.U) k := by
              simpa [z, AlgSpace.ofScheme_map_hom] using!
                congrArg (fun l : AlgSpace.ofScheme.obj E.unop.U ⟶ C.unop.object.V =>
                  l.hom.app (op E.unop.U) (𝟙 E.unop.U)) hChart
            _ = _ := by
              have hy : (yoneda.obj C.unop.U).map k.op (𝟙 C.unop.U) = k :=
                Category.comp_id k
              have h := NatTrans.naturality_apply C.unop.chart.inv.hom k.op (𝟙 C.unop.U)
              change C.unop.chart.inv.hom.app (op E.unop.U)
                ((yoneda.obj C.unop.U).map k.op (𝟙 C.unop.U)) = _ at h
              rw [hy] at h
              exact h
        let x := Functor.elementsMk C.unop.object.V.obj (op C.unop.U) (z C.unop)
        let y := Functor.elementsMk C.unop.object.V.obj (op E.unop.U)
          (φ.hom.app (op E.unop.U) (z E.unop))
        let m : x ⟶ y := ⟨k.op, hz.symm⟩
        change ULift.up ((globalFunctionsMap φ.hom s).1
            (Functor.elementsMk E.unop.object.V.obj (op E.unop.U) (z E.unop))) =
          ULift.up (Scheme.Γ.map (U.map f.unop).op (s.1 x))
        erw [globalFunctionsMap_apply_val]
        change ULift.up (s.1 y) = ULift.up (Scheme.Γ.map (U.map f.unop).op (s.1 x))
        rw [hMap]
        exact congrArg ULift.up (s.2 m).symm }
  let eval := eval₀ ≫ τ
  have hEval (C : SchemeChartEtaleObjectData X) (s : globalFunctions C.object.V.obj) :
      (eqToHom (hΓ C)) (eval.app (op C) s) =
        ULift.up (s.1 (Functor.elementsMk C.object.V.obj (op C.U)
          (C.chart.inv.hom.app (op C.U) (𝟙 C.U)))) := by
    have hτ : τ.app (op C) = eqToHom (hΓ C).symm := by
      change (Scheme.Γ ⋙ L).map
        (eqToHom (show T.obj C = C.U from (Q.obj C).fiber.2)).op ≫
          (eqToHom hRing).app (op C) = _
      simp only [eqToHom_op, eqToHom_map, eqToHom_app, eqToHom_trans]
    have hCancel : τ.app (op C) ≫ eqToHom (hΓ C) = 𝟙 _ := by
      rw [hτ, eqToHom_trans, eqToHom_refl]
    change (τ.app (op C) ≫ eqToHom (hΓ C)) (eval₀.app (op C) s) = _
    rw [hCancel]
    rfl
  let α : p.op ⋙ P ⟶ p.op ⋙ D.obj := eval ≫ r.inv.app Rfl
  let ψ : P ⟶ D.obj := Functor.IsCoverDense.sheafHom α
  let β : R ⟶ D := (B.homEquiv P D).symm ψ
  have hβ : B.unit.app P ≫ β.hom = ψ := by
    exact (B.homEquiv_apply P D β).symm.trans ((B.homEquiv P D).apply_symm_apply ψ)
  have hRestrict : Functor.whiskerLeft p.op (B.unit.app P ≫ β.hom) ≫ r.hom.app Rfl = eval := by
    rw [hβ, Functor.IsCoverDense.sheafHom_restrict_eq]
    simp [α]
  refine ⟨(A.homEquiv R Rfl).symm β, ?_⟩
  dsimp only
  intro C s
  change (eqToHom (hΓ C))
    ((r.hom.app Rfl).app (op C) ((A.homEquiv R Rfl ((A.homEquiv R Rfl).symm β)).hom.app
      (op C.object) ((B.unit.app P).app (op C.object) s))) = _
  rw [Equiv.apply_symm_apply]
  have h := congrArg (fun t : p.op ⋙ P ⟶ q.op ⋙ Rfl.obj => t.app (op C) s) hRestrict
  change (r.hom.app Rfl).app (op C) (β.hom.app (op C.object)
    ((B.unit.app P).app (op C.object) s)) = eval.app (op C) s at h
  rw [h]
  exact hEval C s

set_option backward.isDefEq.respectTransparency false in
/-- The structure map carried by `bigFlatStructureMapFromChartDataPack`. -/
@[no_expose]
noncomputable def bigFlatStructureMapFromChartData
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    (_hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) :
    let X := sliceExtension F
    let J := etaleTopology X
    let R := structureSheafCommRing X
    let Rfl := site.structureSheafAsSmall.{0, 1, 1}
    let K := (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
      site.siteTopology
    let p := inducedFunctor (fun A : SchemeChartEtaleObjectData X => A.object)
    let q := schemeChartToBigFlat F ⋙
      (AsSmall.up : Pseudofunctor.CoGrothendieck F ⥤ AsSmall.{1} _)
    ∀ (g : GeometricMorphism J K)
      (_d : g.R ⋙ sheafToPresheaf J (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj p.op ≅
        sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
      (_r : Sheaf.ringedDirectImage g ⋙ sheafToPresheaf J CommRingCat.{1} ⋙
            (Functor.whiskeringLeft _ _ _).obj p.op ≅
          sheafToPresheaf K CommRingCat.{1} ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
      (_hΓ : ∀ (A : SchemeChartEtaleObjectData X),
        Rfl.obj.obj (op (q.obj A)) =
          CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op A.U)))),
      (Sheaf.ringedInverseImage g).obj R ⟶ Rfl := by
  intro X J R Rfl K p q g d _r hΓ
  exact (bigFlatStructureMapFromChartDataPack F hF hStk site _hDM g d _r hΓ).1

set_option backward.isDefEq.respectTransparency false in
/-- Given the ring comparison and the chart sections identification, the structure map exists
and evaluates a global function at the identity section of the chart. -/
@[blueprint "big_flat_structure_map_from_chart_data"]
theorem bigFlatStructureMapFromChartData_exists
    {S : Scheme.{0}}
    (F : Pseudofunctor (LocallyDiscrete (Over S)ᵒᵖ) Cat.{0, 1})
    (hF : ∀ U : (Over S)ᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (hStk : F.IsStack (Scheme.fppfTopology.over S))
    (site : @StackBigFlatSite S F (fun T => hF (op T)))
    (_hDM : IsDeligneMumford (StackOver.ofSlice F hF hStk).X) :
    let X := sliceExtension F
    let J := etaleTopology X
    let R := structureSheafCommRing X
    let Rfl := site.structureSheafAsSmall.{0, 1, 1}
    let K := (AsSmall.down : AsSmall.{1} (Pseudofunctor.CoGrothendieck F) ⥤ _).inducedTopology
      site.siteTopology
    let p := inducedFunctor (fun A : SchemeChartEtaleObjectData X => A.object)
    let q := schemeChartToBigFlat F ⋙
      (AsSmall.up : Pseudofunctor.CoGrothendieck F ⥤ AsSmall.{1} _)
    ∀ (g : GeometricMorphism J K)
      (_d : g.R ⋙ sheafToPresheaf J (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj p.op ≅
        sheafToPresheaf K (Type 1) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
      (r : Sheaf.ringedDirectImage g ⋙ sheafToPresheaf J CommRingCat.{1} ⋙
            (Functor.whiskeringLeft _ _ _).obj p.op ≅
          sheafToPresheaf K CommRingCat.{1} ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
      (_hΓ : ∀ (A : SchemeChartEtaleObjectData X),
        Rfl.obj.obj (op (q.obj A)) =
          CommRingCat.of (ULift.{1} (Scheme.Γ.obj (op A.U)))),
      ∃ (sm : (Sheaf.ringedInverseImage g).obj R ⟶ Rfl),
        let β := (Sheaf.RingedToposMorphism.ringedInverseDirectAdjunction g).homEquiv R Rfl sm
        let η := (sheafificationAdjunction J CommRingCat.{1}).unit.app (structurePresheaf X)
        ∀ (A : SchemeChartEtaleObjectData X) (s : globalFunctions A.object.V.obj),
          (eqToHom (_hΓ A))
            ((r.hom.app Rfl).app (op A) (β.hom.app (op A.object) (η.app (op A.object) s))) =
          ULift.up (s.1 (Functor.elementsMk A.object.V.obj (op A.U)
            (A.chart.inv.hom.app (op A.U) (𝟙 A.U)))) := by
  intro X J R Rfl K p q g d r hΓ
  exact ⟨(bigFlatStructureMapFromChartDataPack F hF hStk site _hDM g d r hΓ).1,
    (bigFlatStructureMapFromChartDataPack F hF hStk site _hDM g d r hΓ).2⟩

end HodgeAtoms.Stack
