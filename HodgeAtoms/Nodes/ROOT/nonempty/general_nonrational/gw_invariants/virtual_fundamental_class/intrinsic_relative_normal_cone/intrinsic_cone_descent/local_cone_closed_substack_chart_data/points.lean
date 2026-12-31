module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.trivialization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.normal_cone_quotient_substack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_data
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_quotient_atlas_public.translation_quotient_comparison.comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.local_cone_closed_substack_chart_data.factors
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.of_slice_helpers

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory MonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Cones

namespace HodgeAtoms.Stack

/-- Every point of the cone, pushed into the cone substack, goes to a quotient object with a
trivialization at the section of that point. -/
theorem exists_trivialization_coneSubstack_point {U : Scheme.{0}} (Z : StackOver U)
    (A B : Sheaf (Scheme.fppfTopology.over U) AddCommGrpCat.{0}) (δ : A ⟶ B)
    (C Bs : Over U) (iC : C ⟶ Bs)
    (e : ∀ T : Over U, (T ⟶ Bs) → B.obj.obj (op T))
    (he : ∀ T, Function.Injective (e T))
    (j : ∀ T : Over U, (T ⟶ C) → B.obj.obj (op T))
    (hj : ∀ T z, j T z = e T (z ≫ iC))
    (hinj : ∀ T, Function.Injective (j T))
    (hnat : ∀ {W T : Over U} (g : W ⟶ T) (z : T ⟶ C), j W (g ≫ z) = B.obj.map g.op (j T z))
    (htrans : ∀ (W : Over U) (φ : A.obj.obj (op W)) (z : W ⟶ C),
      ∃ z', j W z' = δ.hom.app (op W) φ + j W z)
    (eG : Z.X.toSchPseudofunctor.CoGrothendieck ≌
      (abelianQuotientStack (Scheme.fppfTopology.over U) A B δ).CoGrothendieck)
    (hlift : ∀ {x y : Z.X.toSchPseudofunctor.CoGrothendieck} (m : x ⟶ y),
      Functor.IsHomLift (Over.forget U) m.base (eG.functor.map m).base)
    (Y : StackInGroupoids.{0}) (ι : Y.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor) :
    letI := normalConeFactorsClosedUnderMapObjInstance (Scheme.fppfTopology.over U) A B δ
      (yoneda.obj C) j
    ∀ (eQ : Y.toSchPseudofunctor.CoGrothendieck ≌
        (normalConeObjectProperty (Scheme.fppfTopology.over U) A B δ
          (yoneda.obj C) j).fullsubcategory.CoGrothendieck)
      (inc : Pseudofunctor.CoGrothendieck.map ι ⋙ eG.functor ≅
        eQ.functor ⋙ Pseudofunctor.CoGrothendieck.map
          (normalConeObjectProperty (Scheme.fppfTopology.over U) A B δ (yoneda.obj C) j).ι)
      (_ : ∀ x, Functor.IsHomLift (Over.forget U) (𝟙 x.base) (inc.hom.app x).base)
      (am : (schemeStack Bs.left).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      (_ : ∀ (T : Over U) (t : T ⟶ Bs),
        ∃ (q : sliceQuotientObjects (Scheme.fppfTopology.over U) A B δ T)
          (e' : eG.functor.obj ⟨T.left, (am.app ⟨op T.left⟩).toFunctor.obj ⟨⟨t.left⟩⟩⟩ ≅
            (⟨T, q⟩ : (abelianQuotientStack (Scheme.fppfTopology.over U) A B δ).CoGrothendieck)),
          Nonempty (QuotientObject.Trivialization (Scheme.fppfTopology.over U) A B δ T q (e T t)) ∧
            Functor.IsHomLift (Over.forget U) (𝟙 T.left) e'.hom.base)
      (aC : (schemeStack C.left).toSchPseudofunctor ⟶ Y.toSchPseudofunctor)
      (_ : ∀ (T : Over U) (z : T ⟶ C),
        (am.app ⟨op T.left⟩).toFunctor.obj ⟨⟨(z ≫ iC).left⟩⟩ ⟶
          (ι.app ⟨op T.left⟩).toFunctor.obj ((aC.app ⟨op T.left⟩).toFunctor.obj ⟨⟨z.left⟩⟩))
      (T : Over U) (z : T ⟶ C),
      ∃ (q : (normalConeObjectProperty (Scheme.fppfTopology.over U) A B δ
            (yoneda.obj C) j).fullsubcategory.obj ⟨op T⟩)
        (e' : eQ.functor.obj ⟨T.left, (aC.app ⟨op T.left⟩).toFunctor.obj ⟨⟨z.left⟩⟩⟩ ≅
          (⟨T, q⟩ : (normalConeObjectProperty (Scheme.fppfTopology.over U) A B δ
            (yoneda.obj C) j).fullsubcategory.CoGrothendieck)),
        Nonempty (QuotientObject.Trivialization (Scheme.fppfTopology.over U) A B δ T
          (((normalConeObjectProperty (Scheme.fppfTopology.over U) A B δ
            (yoneda.obj C) j).ι.app ⟨op T⟩).toFunctor.obj q) (j T z)) ∧
          Functor.IsHomLift (Over.forget U) (𝟙 T.left) e'.hom.base := by
  let := normalConeFactorsClosedUnderMapObjInstance (Scheme.fppfTopology.over U) A B δ
    (yoneda.obj C) j
  intro eQ inc hinc am hat aC m T z
  let N := normalConeObjectProperty (Scheme.fppfTopology.over U) A B δ (yoneda.obj C) j
  obtain ⟨q₀, e₀, ⟨τ⟩, he₀⟩ := hat T (z ≫ iC)
  have hfac : (normalConeObjectProperty (Scheme.fppfTopology.over U) A B δ
      (yoneda.obj C) j).prop ⟨op T⟩ q₀ :=
    Eq.mpr (normalConeObjectProperty_prop (Scheme.fppfTopology.over U) A B δ (yoneda.obj C) j
        ⟨op T⟩ q₀)
      ((normalConeFactors_iff_of_section A B δ C Bs iC e he j hj hinj hnat htrans
        T q₀ _ τ).2 ⟨z, rfl⟩)
  let x := (aC.app ⟨op T.left⟩).toFunctor.obj ⟨⟨z.left⟩⟩
  let m' := m T z
  have : IsIso m' := by
    have : IsGroupoid (Z.X.toSchPseudofunctor.obj ⟨op T.left⟩) := Z.X.isGroupoid _
    exact IsGroupoid.all_isIso _
  let y : Y.toSchPseudofunctor.CoGrothendieck := ⟨T.left, x⟩
  have : ∀ W, ((N.ι).app W).toFunctor.Faithful := fun W => (N.prop W).faithful_ι
  have : ∀ W, ((N.ι).app W).toFunctor.Full := fun W => (N.prop W).full_ι
  have : (Pseudofunctor.CoGrothendieck.map N.ι).Faithful :=
    coGrothendieck_map_faithful N.ι (fun U => inferInstance)
  have : (Pseudofunctor.CoGrothendieck.map N.ι).Full :=
    coGrothendieck_map_full N.ι (fun U => inferInstance)
  let mG := (Pseudofunctor.CoGrothendieck.ι Z.X.toSchPseudofunctor T.left).map (inv m')
  let total := inc.symm.app y ≪≫ eG.functor.mapIso
    ((Pseudofunctor.CoGrothendieck.ι Z.X.toSchPseudofunctor T.left).mapIso (asIso m').symm) ≪≫ e₀
  let q : N.fullsubcategory.obj ⟨op T⟩ := ⟨q₀, hfac⟩
  let e₁ : eQ.functor.obj y ≅ (⟨T, q⟩ : N.fullsubcategory.CoGrothendieck) :=
    (Pseudofunctor.CoGrothendieck.map N.ι).preimageIso (X := eQ.functor.obj y) (Y := ⟨T, q⟩) total
  refine ⟨q, e₁, ⟨(hj T z).symm ▸ τ⟩, ?_⟩
  have h0 : e₁.hom.base = total.hom.base :=
    congrArg (fun f => f.base) ((Pseudofunctor.CoGrothendieck.map N.ι).map_preimage
      (X := eQ.functor.obj y) (Y := ⟨T, q⟩) total.hom)
  have h1 : Functor.IsHomLift (Over.forget U) (𝟙 T.left) (inc.inv.app y).base := by
    have : Functor.IsHomLift (Over.forget U) (𝟙 T.left)
        ((Pseudofunctor.CoGrothendieck.forget _).mapIso (inc.app y)).hom := hinc y
    exact CategoryTheory.IsHomLift.lift_id_inv (p := Over.forget U) T.left
      ((Pseudofunctor.CoGrothendieck.forget _).mapIso (inc.app y))
  have h2 : Functor.IsHomLift (Over.forget U) (𝟙 T.left) (eG.functor.map mG).base := hlift mG
  have h3 : Functor.IsHomLift (Over.forget U) (𝟙 T.left) e₀.hom.base := he₀
  have h23 : Functor.IsHomLift (Over.forget U) (𝟙 T.left)
      ((eG.functor.map mG).base ≫ e₀.hom.base) :=
    @CategoryTheory.IsHomLift.comp_of_lift_id _ _ _ _ (Over.forget U) T.left _ _ _
      (eG.functor.map mG).base e₀.hom.base h2 h3
  have h4 : Functor.IsHomLift (Over.forget U) (𝟙 T.left)
      ((inc.inv.app y).base ≫ (eG.functor.map mG).base ≫ e₀.hom.base) :=
    @CategoryTheory.IsHomLift.comp_of_lift_id _ _ _ _ (Over.forget U) T.left _ _ _
      (inc.inv.app y).base ((eG.functor.map mG).base ≫ e₀.hom.base) h1 h23
  rw [h0]
  exact h4

end HodgeAtoms.Stack
