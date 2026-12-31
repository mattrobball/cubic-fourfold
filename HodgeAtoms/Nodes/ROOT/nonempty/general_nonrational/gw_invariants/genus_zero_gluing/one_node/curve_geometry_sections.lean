module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marks_open
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.section_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_local
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_total_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_vertical
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_family_point
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_point_lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.node_family_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.vector_quotient_stack_algebraic.slice_action_map_inclusion
public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open CategoryTheory.Pseudofunctor (CoGrothendieck)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
set_option quotPrecheck false in
/-- The map to `Y` of the stable map `z`. -/
local notation "target(" Y "," n "," β "," z ")" =>
  (CoGrothendieck.fiber ((stableMapFamily Y n β).obj z)).of.obj.map ≫
    pullback.fst (SmoothProjectiveComplexVariety.structureMap Y) ((stableMapFamily Y n β).obj z).base.hom

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
set_option quotPrecheck false
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => (stableMapDMRealization Y n β).X
local notation "U(" T ")" => twoFibreProductStack (T).p (T).q
local notation "π(" T ")" => TauCeti.Stack.twoFiberProduct.fst.{1,0} (T).p (T).q
local notation "Cell(" X "," Y ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory (F := StackInGroupoids.toSchPseudofunctor X)
    (G := StackInGroupoids.toSchPseudofunctor Y)) f g
local notation "ob(" X "," S ")" => (StackInGroupoids.toSchPseudofunctor X).obj ⟨op S⟩
local notation "at(" S "," w ")" => CoGrothendieck.mk S w

variable {Y : SmoothProjectiveComplexVariety} {n : ℕ} {β : H₂(Y)}
  (T : PrestableTheory Y n β) (m : CurveStackModel n T.q T.theory.b)
local notation "K" => stableMapCurve Y n β
local notation "SS(" p ")" => SectionStack K stableMapCurveBase stableMapCurve_isPullback p
local notation "pt(" m "," S "," w ")" => (CurveStackModel.point m T.p S w).hom
local notation "om(" m "," z ")" => CurveStackModel.family m (fib[T.p,⟨op (CoGrothendieck.base z)⟩].obj (CoGrothendieck.fiber z))

@[blueprint "HodgeAtoms.Stack.curveModelGeometrySections"]
theorem curveModelGeometrySections
    (D : CoGrothendieck M(Y,n,β).toSchPseudofunctor ⥤ Scheme.{0})
    (c : ∀ z, D.obj z ⟶ z.base)
    (hp : ∀ {z w} (f : z ⟶ w), IsPullback (D.map f) (c z) (c w) f.base)
    (total : ∀ z : CoGrothendieck M(Y,n,β).toSchPseudofunctor,
      (om(m,z)).space.left.obj ≅ yoneda.obj (D.obj z))
    (hb : ∀ z, (total z).hom ≫ yoneda.map (c z) = (om(m,z)).space.hom.hom)
    (hn : ∀ {z w : CoGrothendieck M(Y,n,β).toSchPseudofunctor} (f : z ⟶ w),
      HodgeAtoms.markedCurveTotalMap ((CoGrothendieck.map (T.p.vcomp m.b)).map f) ≫ (total w).hom =
        (total z).hom ≫ yoneda.map (D.map f)) :
    ∃ A : SectionStack D c hp π(T), ∀ (S : Scheme.{0}) (w : ob(U(T),S)),
      pt(m,S,w) ≫ (total at(S,w.fst)).hom = yoneda.map (A.point at(S,w)).1 := by
  let a : ∀ w : CoGrothendieck (U(T)).toSchPseudofunctor,
      w.base ⟶ D.obj ((CoGrothendieck.map π(T)).obj w) :=
    fun w => yoneda.preimage
      ((m.point T.p w.base w.fiber).hom ≫ (total ((CoGrothendieck.map π(T)).obj w)).hom)
  have ha : ∀ w, yoneda.map (a w) =
      (m.point T.p w.base w.fiber).hom ≫ (total ((CoGrothendieck.map π(T)).obj w)).hom :=
    fun w => yoneda.map_preimage _
  have h1 : ∀ w, a w ≫ c ((CoGrothendieck.map π(T)).obj w) = 𝟙 w.base := by
    intro w
    apply yoneda.map_injective
    rw [yoneda.map_comp, ha, yoneda.map_id, Category.assoc, hb]
    have hpt := congrArg InducedCategory.Hom.hom ((nodeFamilyPoint m T.p).1 w.base w.fiber)
    exact hpt
  have h2 : ∀ {w w' : CoGrothendieck (U(T)).toSchPseudofunctor} (f : w ⟶ w'),
      a w ≫ D.map ((CoGrothendieck.map π(T)).map f) = f.base ≫ a w' := by
    intro w w' f
    apply yoneda.map_injective
    rw [yoneda.map_comp, yoneda.map_comp, ha, ha, Category.assoc,
      ← hn ((CoGrothendieck.map π(T)).map f), ← Category.assoc]
    exact congrArg (· ≫ (total ((CoGrothendieck.map π(T)).obj w')).hom)
      ((nodeFamilyPoint m T.p).2 f)
  have h3 : ∀ (S : Scheme.{0}) (u u' : (U(T)).toSchPseudofunctor.obj ⟨op S⟩)
      (θ : ((π(T)).app ⟨op S⟩).toFunctor.obj u ⟶ ((π(T)).app ⟨op S⟩).toFunctor.obj u'),
      a (CoGrothendieck.mk S u) ≫
          D.map ((CoGrothendieck.ι M(Y,n,β).toSchPseudofunctor S).map θ) =
        a (CoGrothendieck.mk S u') →
      ∃! e : u ⟶ u', ((π(T)).app ⟨op S⟩).toFunctor.map e = θ := by
    intro S u u' θ hθ
    refine nodePointLift m T.p S u u' θ ?_
    apply InducedCategory.hom_ext
    apply (cancel_mono
      (total (CoGrothendieck.mk S (((π(T)).app ⟨op S⟩).toFunctor.obj u'))).hom).mp
    have hh := congrArg yoneda.map hθ
    rw [yoneda.map_comp, ha, ha] at hh
    have hv := hn ((CoGrothendieck.ι M(Y,n,β).toSchPseudofunctor S).map θ)
    rw [coGrothendieck_map_ι_map, markedCurveTotalMap_ι] at hv
    rw [InducedCategory.comp_hom, Category.assoc]
    erw [hv]
    exact hh
  have h4 : ∀ (S : Scheme.{0}) (m0 : M(Y,n,β).toSchPseudofunctor.obj ⟨op S⟩)
      (s : S ⟶ D.obj (CoGrothendieck.mk S m0)), s ≫ c (CoGrothendieck.mk S m0) = 𝟙 S →
      ∃ (u : (U(T)).toSchPseudofunctor.obj ⟨op S⟩)
        (θ : m0 ≅ ((π(T)).app ⟨op S⟩).toFunctor.obj u),
        s ≫ D.map ((CoGrothendieck.ι M(Y,n,β).toSchPseudofunctor S).map θ.hom) =
          a (CoGrothendieck.mk S u) := by
    intro S m0 s hs
    let t : LocallyDiscrete Scheme.{0}ᵒᵖ := ⟨op S⟩
    let b0 := fib[T.p,⟨op S⟩].obj m0
    let z0 : CoGrothendieck M(Y,n,β).toSchPseudofunctor := CoGrothendieck.mk S m0
    let φ : yoneda.obj S ⟶ (m.family b0).space.left.obj :=
      yoneda.map s ≫ (total z0).inv
    have hφ : φ ≫ (m.family b0).space.hom.hom = 𝟙 (yoneda.obj S) := by
      have e : φ ≫ (m.family b0).space.hom.hom = yoneda.map (s ≫ c z0) := by
        show (yoneda.map s ≫ (total z0).inv) ≫ (m.family b0).space.hom.hom = _
        calc (yoneda.map s ≫ (total z0).inv) ≫ (m.family b0).space.hom.hom
            = (yoneda.map s ≫ (total z0).inv) ≫ ((total z0).hom ≫ yoneda.map (c z0)) :=
              congrArg ((yoneda.map s ≫ (total z0).inv) ≫ ·) (hb z0).symm
          _ = yoneda.map s ≫ ((total z0).inv ≫ (total z0).hom) ≫ yoneda.map (c z0) :=
              (Category.assoc _ _ _).trans
                (congrArg (yoneda.map s ≫ ·) (Category.assoc _ _ _).symm)
          _ = yoneda.map (s ≫ c z0) := by
              have h1 : (total z0).inv ≫ (total z0).hom = 𝟙 _ := Iso.inv_hom_id _
              rw [h1, Category.id_comp, ← yoneda.map_comp]
      rw [e, hs, yoneda.map_id]
    let p : AlgSpace.ofScheme.obj S ⟶ (m.family b0).space.left :=
      InducedCategory.Hom.mk φ
    have hp : p ≫ (m.family b0).space.hom = 𝟙 _ :=
      InducedCategory.hom_ext (by rw [InducedCategory.comp_hom]; exact hφ)
    let y : (curvePseudofunctor n).obj ⟨op S⟩ :=
      Functor.elementsMk _ (fib[m.b,⟨op S⟩].obj b0) ⟨p, hp⟩
    haveI : (fib[m.c,t].prod' fib[T.q.vcomp T.theory.b,t]).IsEquivalence :=
      m.curve_equiv t
    obtain ⟨x, ⟨θF⟩⟩ := Functor.EssSurj.mem_essImage
      (fib[m.c,t].prod' fib[T.q.vcomp T.theory.b,t]) (y, fib[T.theory.b,t].obj b0)
    let η : fib[m.c,t].obj x ⟶ y := θF.hom.1
    let ηinv : y ⟶ fib[m.c,t].obj x := θF.inv.1
    have hη : η ≫ ηinv = 𝟙 _ := congrArg Prod.fst θF.hom_inv_id
    have hη' : ηinv ≫ η = 𝟙 _ := congrArg Prod.fst θF.inv_hom_id
    let bx := fib[T.q,⟨op S⟩].obj x
    let φb : fib[m.b,t].obj bx ⟶ fib[m.b,t].obj b0 :=
      cellAt m.comm.hom t x ≫ η.hom
    let φbinv : fib[m.b,t].obj b0 ⟶ fib[m.b,t].obj bx :=
      ηinv.hom ≫ cellAt m.comm.inv t x
    have hφb : φb ≫ φbinv = 𝟙 _ := by
      show (cellAt m.comm.hom t x ≫ η.hom) ≫ (ηinv.hom ≫ cellAt m.comm.inv t x) = 𝟙 _
      have e1 : η.hom ≫ ηinv.hom = 𝟙 _ := congrArg Functor.Elements.Hom.hom hη
      rw [Category.assoc, ← Category.assoc η.hom ηinv.hom (cellAt m.comm.inv t x), e1,
        Category.id_comp]
      exact congrArg (fun r => cellAt r t x) m.comm.hom_inv_id
    have hφb' : φbinv ≫ φb = 𝟙 _ := by
      show (ηinv.hom ≫ cellAt m.comm.inv t x) ≫ (cellAt m.comm.hom t x ≫ η.hom) = 𝟙 _
      have e2 : cellAt m.comm.inv t x ≫ cellAt m.comm.hom t x = 𝟙 _ :=
        congrArg (fun r => cellAt r t x) m.comm.inv_hom_id
      rw [Category.assoc, ← Category.assoc (cellAt m.comm.inv t x) (cellAt m.comm.hom t x)
        η.hom, e2, Category.id_comp]
      exact congrArg Functor.Elements.Hom.hom hη'
    haveI : (fib[m.b,t].prod' fib[T.theory.b,t]).IsEquivalence := m.base_equiv t
    let Ψ : (fib[m.b,t].prod' fib[T.theory.b,t]).obj bx ≅
        (fib[m.b,t].prod' fib[T.theory.b,t]).obj b0 :=
      { hom := (φb, θF.hom.2)
        inv := (φbinv, θF.inv.2)
        hom_inv_id := by
          apply Prod.ext
          · exact hφb
          · have h := congrArg Prod.snd θF.hom_inv_id
            exact h
        inv_hom_id := by
          apply Prod.ext
          · exact hφb'
          · have h := congrArg Prod.snd θF.inv_hom_id
            exact h }
    let εiso : bx ≅ b0 := (fib[m.b,t].prod' fib[T.theory.b,t]).preimageIso Ψ
    have hε : fib[m.b,t].map εiso.hom = φb := by
      have h := congrArg Prod.fst ((fib[m.b,t].prod' fib[T.theory.b,t]).map_preimage Ψ.hom)
      exact h
    let u : (U(T)).toSchPseudofunctor.obj ⟨op S⟩ := ⟨m0, x, εiso.symm⟩
    have he : fib[m.b,t].map εiso.hom =
        cellAt m.comm.hom t x ≫ η.hom ≫ 𝟙 (fib[m.b,t].obj b0) := by
      rw [hε, Category.comp_id]
    have hc : fib[T.p,t].map (𝟙 m0) =
        cellAt (twoFibreProductComm T.p T.q).hom t u ≫
          fib[T.q,t].map (𝟙 x) ≫ εiso.hom := by
      have e1 : cellAt (twoFibreProductComm T.p T.q).hom t u = εiso.inv := rfl
      have e2 : fib[T.p,t].map (𝟙 m0) = 𝟙 (fib[T.p,t].obj m0) :=
        CategoryTheory.Functor.map_id _ _
      have e3 : fib[T.q,t].map (𝟙 x) = 𝟙 (fib[T.q,t].obj x) :=
        CategoryTheory.Functor.map_id _ _
      have e4 : 𝟙 (fib[T.q,t].obj x) ≫ εiso.hom = εiso.hom := Category.id_comp _
      have e5 : εiso.inv ≫ εiso.hom = 𝟙 (fib[T.p,t].obj m0) := Iso.inv_hom_id εiso
      rw [e1, e2, e3, e4, e5]
    have hpt := nodeSectionPoint m T.p S u m0 x y (𝟙 m0) (𝟙 x) εiso.hom η
      (𝟙 (fib[m.b,t].obj b0)) he hc
    have hpt' : m.point T.p S u = p := by
      calc m.point T.p S u
          = m.point T.p S u ≫ m.familyMap (fib[T.p,t].map (𝟙 m0)) := by
            have e : m.familyMap (fib[T.p,t].map (𝟙 m0)) = 𝟙 _ := by
              show (familyHom (fib[m.b,t].map (fib[T.p,t].map (𝟙 m0)))).left = 𝟙 _
              rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, familyHom_id]
              rfl
            rw [e]
            exact (Category.comp_id _).symm
        _ = y.val.section_ ≫ (familyHom (𝟙 (fib[m.b,t].obj b0))).left := hpt
        _ = p := by
            rw [familyHom_id]
            show y.val.section_ ≫ 𝟙 _ = p
            rw [Category.comp_id]
    refine ⟨u, Iso.refl m0, ?_⟩
    have esimp : D.map ((CoGrothendieck.ι M(Y,n,β).toSchPseudofunctor S).map
        (Iso.refl m0).hom) = 𝟙 (D.obj (CoGrothendieck.mk S m0)) := by
      simp only [Iso.refl_hom, CategoryTheory.Functor.map_id]
      rfl
    rw [esimp, Category.comp_id]
    apply yoneda.map_injective
    rw [ha, hpt']
    show yoneda.map s = (yoneda.map s ≫ (total z0).inv) ≫ (total z0).hom
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  obtain ⟨A, hA⟩ := exists_sectionStack_of_points D c hp π(T) a h1 h2 h3 h4
  refine ⟨A, fun S w => ?_⟩
  rw [hA (CoGrothendieck.mk S w), ha]
  rfl

end HodgeAtoms.Stack
