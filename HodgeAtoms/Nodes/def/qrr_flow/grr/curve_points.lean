module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_family
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.marked_map_total
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.stable_map_psi_power.presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.forgetting_section_powers.presentation_point
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.g_eq_of_hom
import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.class_zero_trivial
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.effective_descent.cgMap_iota_map
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.is_prestack_public.map_comp_cartesianLift
import HodgeAtoms.Nodes.«def».stack_layer.marked_map_slice_pseudofunctor.is_prestack
import TauCeti.CategoryTheory.FiberedCategory.CoGrothendieck.Map

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.stable_curve
public import HodgeAtoms.Nodes.«def».qrr_twisted_evaluation_cycle.stable_map_universal_curve_public.proj
import HodgeAtoms.Nodes.«def».qrr_flow.grr.slice_points.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.pulled_points
import HodgeAtoms.Nodes.«def».qrr_flow.grr.boundary_cycle
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.Hom
import HodgeAtoms.Nodes.«def».qrr_flow.grr.point_laws
public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.def.stack_layer.slice_extension
namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option cleanup.letToHave false

variable {Y : SmoothProjectiveComplexVariety} {n : ℕ}
  {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}

set_option quotPrecheck false in
/-- The object `x` of the stack `F` over the scheme `T`, in the total category. -/
local notation "at(" F "," T "," x ")" => (Pseudofunctor.CoGrothendieck.ι F T).obj x
set_option quotPrecheck false in
/-- The curve of an object of the stable-map stack. -/
local notation "crv(" z ")" => PointedPrestableFamily.total (PrestableMap.curve
  (ObjectProperty.FullSubcategory.obj (Core.of (Pseudofunctor.CoGrothendieck.fiber
    ((stableMapFamily Y n β).obj z)))))


open CategoryTheory.Pseudofunctor (CoGrothendieck)
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
set_option quotPrecheck false in
local notation "target(" Y "," n "," β "," z ")" =>
  (Pseudofunctor.CoGrothendieck.fiber ((stableMapFamily Y n β).obj z)).of.obj.map ≫
    pullback.fst (SmoothProjectiveComplexVariety.structureMap Y)
      ((stableMapFamily Y n β).obj z).base.hom

/-- Factor the image of a cartesian lift using the naturality isomorphism. -/
theorem qrrFlowGRRCartesianFactor {U M : SchPseudofunctor.{0}} (π : U ⟶ M)
    {T S : Scheme.{0}} (u : U.obj ⟨op S⟩) (f : T ⟶ S) :
    (CoGrothendieck.map π).map (CoGrothendieck.cartesianLift u f) =
      (CoGrothendieck.ι M T).map ((Cat.Hom.toNatIso (π.naturality f.op.toLoc)).hom.app u) ≫
        CoGrothendieck.cartesianLift ((π.app ⟨op S⟩).toFunctor.obj u) f := by
  refine (CoGrothendieck.eq_ι_map_comp_cartesianLift _).trans ?_
  rw [CoGrothendieck.map_map_cartesianLift_fiber]
  rfl

/-- Naturality of the point assignment follows by factoring through a cartesian lift. -/
theorem qrrFlowGRRSectionTransport (D : StableMapUniversalCurve Y n β) :
    let M := (stableMapDMRealization Y n β).X.toSchPseudofunctor
    let U := D.curve.toSchPseudofunctor
    let C := stableMapFamily Y n β
    let tot := CoGrothendieck.map D.proj
    ∀ (pt' : ∀ (T : Scheme.{0}) (m : M.obj ⟨op T⟩) (u : U.obj ⟨op T⟩),
      (m ≅ ((D.proj).app ⟨op T⟩).toFunctor.obj u) → (T ⟶ crv(at(M,T,m)))),
    (∀ (T : Scheme.{0}) (m₁ m₂ : M.obj ⟨op T⟩) (θ : m₁ ⟶ m₂)
      (u₁ u₂ : U.obj ⟨op T⟩) (ψ : u₁ ⟶ u₂)
      (α₁ : m₁ ≅ ((D.proj).app ⟨op T⟩).toFunctor.obj u₁)
      (α₂ : m₂ ≅ ((D.proj).app ⟨op T⟩).toFunctor.obj u₂),
      θ ≫ α₂.hom = α₁.hom ≫ ((D.proj).app ⟨op T⟩).toFunctor.map ψ →
      pt' T m₁ u₁ α₁ ≫ markedMapCurveMap
        (C.map ((Pseudofunctor.CoGrothendieck.ι M T).map θ)) = pt' T m₂ u₂ α₂) →
    (∀ {T T' : Scheme.{0}} (φ : T ⟶ T') (m' : M.obj ⟨op T'⟩)
      (u' : U.obj ⟨op T'⟩) (α : m' ≅ ((D.proj).app ⟨op T'⟩).toFunctor.obj u'),
      pt' T (((M.map φ.op.toLoc).toFunctor).obj m')
          (((U.map φ.op.toLoc).toFunctor).obj u')
          (((M.map φ.op.toLoc).toFunctor).mapIso α ≪≫
            (Cat.Hom.toNatIso ((D.proj).naturality φ.op.toLoc)).symm.app u') ≫
        markedMapCurveMap (C.map (Pseudofunctor.CoGrothendieck.cartesianLift m' φ)) =
        φ ≫ pt' T' m' u' α) →
    ∀ {w w' : CoGrothendieck U} (f : w ⟶ w'),
      pt' w.base (tot.obj w).fiber w.fiber (Iso.refl _) ≫ markedMapCurveMap (C.map (tot.map f)) =
      f.base ≫ pt' w'.base (tot.obj w').fiber w'.fiber (Iso.refl _) := by
  intro M U C tot pt' Qv Qpull w w' f
  have hf : f = (Pseudofunctor.CoGrothendieck.ι U w.base).map f.fiber ≫
      Pseudofunctor.CoGrothendieck.cartesianLift w'.fiber f.base :=
    Pseudofunctor.CoGrothendieck.eq_ι_map_comp_cartesianLift f
  have hcart := qrrFlowGRRCartesianFactor D.proj w'.fiber f.base
  have htot : (Pseudofunctor.CoGrothendieck.map D.proj).map f =
      (Pseudofunctor.CoGrothendieck.ι M w.base).map
        (((D.proj).app ⟨op w.base⟩).toFunctor.map f.fiber) ≫
      ((Pseudofunctor.CoGrothendieck.ι M w.base).map
        ((Cat.Hom.toNatIso ((D.proj).naturality f.base.op.toLoc)).hom.app w'.fiber) ≫
      Pseudofunctor.CoGrothendieck.cartesianLift
        (((D.proj).app ⟨op w'.base⟩).toFunctor.obj w'.fiber) f.base) := by
    exact (congrArg (CoGrothendieck.map D.proj).map hf).trans (by
      rw [CategoryTheory.Functor.map_comp, cgMap_ι_map, hcart])
  show pt' w.base ((Pseudofunctor.CoGrothendieck.map D.proj).obj w).fiber w.fiber
      (Iso.refl _) ≫ _ = f.base ≫
    pt' w'.base ((Pseudofunctor.CoGrothendieck.map D.proj).obj w').fiber w'.fiber (Iso.refl _)
  rw [htot, CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, markedMapCurveMap_comp,
    markedMapCurveMap_comp]
  simp only [← Category.assoc]
  have step1 := Qv w.base ((Pseudofunctor.CoGrothendieck.map D.proj).obj w).fiber
    (((D.proj).app ⟨op w.base⟩).toFunctor.obj
      (((U.map f.base.op.toLoc).toFunctor).obj w'.fiber))
    (((D.proj).app ⟨op w.base⟩).toFunctor.map f.fiber)
    w.fiber (((U.map f.base.op.toLoc).toFunctor).obj w'.fiber) f.fiber
    (Iso.refl _) (Iso.refl _) (by simp)
  have step2 := Qv w.base
    (((D.proj).app ⟨op w.base⟩).toFunctor.obj
      (((U.map f.base.op.toLoc).toFunctor).obj w'.fiber))
    (((M.map f.base.op.toLoc).toFunctor).obj
      (((D.proj).app ⟨op w'.base⟩).toFunctor.obj w'.fiber))
    ((Cat.Hom.toNatIso ((D.proj).naturality f.base.op.toLoc)).hom.app w'.fiber)
    (((U.map f.base.op.toLoc).toFunctor).obj w'.fiber)
    (((U.map f.base.op.toLoc).toFunctor).obj w'.fiber) (𝟙 _)
    (Iso.refl _)
    (((M.map f.base.op.toLoc).toFunctor).mapIso (Iso.refl _) ≪≫
      (Cat.Hom.toNatIso ((D.proj).naturality f.base.op.toLoc)).symm.app w'.fiber) (by simp; rfl)
  have step3 := Qpull f.base (((D.proj).app ⟨op w'.base⟩).toFunctor.obj w'.fiber)
    w'.fiber (Iso.refl _)
  rw [step1, step2, step3]
  rfl

/-- Read a point on the absolute curve as a section of the curve of the
underlying stable map. The last identity records the target value. -/
theorem qrrFlowGRRPointsOfTransport (D : StableMapUniversalCurve Y n β) :
    let M := (stableMapDMRealization Y n β).X.toSchPseudofunctor
    let U := D.curve.toSchPseudofunctor
    let π : U ⟶ M := D.proj
    let C := stableMapFamily Y n β
    let tot := Pseudofunctor.CoGrothendieck.map π
    ∀ (pt' : ∀ (T : Scheme.{0}) (m : M.obj ⟨op T⟩) (u : U.obj ⟨op T⟩),
      (m ≅ ((D.proj).app ⟨op T⟩).toFunctor.obj u) → (T ⟶ crv(at(M,T,m)))),
    (∀ (T : Scheme.{0}) (m : M.obj ⟨op T⟩) (u : U.obj ⟨op T⟩)
      (α : m ≅ ((D.proj).app ⟨op T⟩).toFunctor.obj u),
      ∃ h, pt' T m u α ≫ (C.obj at(M,T,m)).fiber.of.obj.curve.toBase = eqToHom h) →
    (∀ (T : Scheme.{0}) (m₁ m₂ : M.obj ⟨op T⟩) (θ : m₁ ⟶ m₂)
      (u₁ u₂ : U.obj ⟨op T⟩) (ψ : u₁ ⟶ u₂)
      (α₁ : m₁ ≅ ((D.proj).app ⟨op T⟩).toFunctor.obj u₁)
      (α₂ : m₂ ≅ ((D.proj).app ⟨op T⟩).toFunctor.obj u₂),
      θ ≫ α₂.hom = α₁.hom ≫ ((D.proj).app ⟨op T⟩).toFunctor.map ψ →
      pt' T m₁ u₁ α₁ ≫ markedMapCurveMap
        (C.map ((Pseudofunctor.CoGrothendieck.ι M T).map θ)) = pt' T m₂ u₂ α₂) →
    (∀ {T T' : Scheme.{0}} (φ : T ⟶ T') (m' : M.obj ⟨op T'⟩)
      (u' : U.obj ⟨op T'⟩) (α : m' ≅ ((D.proj).app ⟨op T'⟩).toFunctor.obj u'),
      pt' T (((M.map φ.op.toLoc).toFunctor).obj m')
          (((U.map φ.op.toLoc).toFunctor).obj u')
          (((M.map φ.op.toLoc).toFunctor).mapIso α ≪≫
            (Cat.Hom.toNatIso ((D.proj).naturality φ.op.toLoc)).symm.app u') ≫
        markedMapCurveMap (C.map (Pseudofunctor.CoGrothendieck.cartesianLift m' φ)) =
        φ ≫ pt' T' m' u' α) →
    (∀ (T : Scheme.{0}) (m₁ m₂ : M.obj ⟨op T⟩) (θ : m₁ ⟶ m₂)
      (u₁ u₂ : U.obj ⟨op T⟩)
      (α₁ : m₁ ≅ ((D.proj).app ⟨op T⟩).toFunctor.obj u₁)
      (α₂ : m₂ ≅ ((D.proj).app ⟨op T⟩).toFunctor.obj u₂),
      pt' T m₁ u₁ α₁ ≫ markedMapCurveMap
          (C.map ((Pseudofunctor.CoGrothendieck.ι M T).map θ)) = pt' T m₂ u₂ α₂ →
      ∃! ψ : u₁ ⟶ u₂, θ ≫ α₂.hom = α₁.hom ≫ ((D.proj).app ⟨op T⟩).toFunctor.map ψ) →
    (∀ (T : Scheme.{0}) (m : M.obj ⟨op T⟩) (s : T ⟶ crv(at(M,T,m))),
        (∃ h, s ≫ (C.obj at(M,T,m)).fiber.of.obj.curve.toBase = eqToHom h) →
        ∃ (u : U.obj ⟨op T⟩) (θ : m ≅ (π.app ⟨op T⟩).toFunctor.obj u), pt' T m u θ = s) →
    (∀ (T : Scheme.{0}) (m : M.obj ⟨op T⟩) (u : U.obj ⟨op T⟩)
      (α : m ≅ (D.proj.app ⟨op T⟩).toFunctor.obj u),
        ((D.f.app ⟨op T⟩).toFunctor.obj u).down.as =
          pt' T m u α ≫ target(Y,n,β,at(M,T,m))) →
    ∃ a : ∀ w : Pseudofunctor.CoGrothendieck U, w.base ⟶ crv(tot.obj w),
      (∀ w, ∃ h, a w ≫ (C.obj (tot.obj w)).fiber.of.obj.curve.toBase = eqToHom h) ∧
      (∀ {w w'} (f : w ⟶ w'), a w ≫ markedMapCurveMap (C.map (tot.map f)) = f.base ≫ a w') ∧
      (∀ (T : Scheme.{0}) (u u' : U.obj ⟨op T⟩)
        (θ : (π.app ⟨op T⟩).toFunctor.obj u ⟶ (π.app ⟨op T⟩).toFunctor.obj u'),
        a at(U,T,u) ≫ markedMapCurveMap
          (C.map ((Pseudofunctor.CoGrothendieck.ι M T).map θ)) = a at(U,T,u') →
        ∃! e : u ⟶ u', (π.app ⟨op T⟩).toFunctor.map e = θ) ∧
      (∀ (T : Scheme.{0}) (m : M.obj ⟨op T⟩) (s : T ⟶ crv(at(M,T,m))),
        (∃ h, s ≫ (C.obj at(M,T,m)).fiber.of.obj.curve.toBase = eqToHom h) →
        ∃ (u : U.obj ⟨op T⟩) (θ : m ≅ (π.app ⟨op T⟩).toFunctor.obj u),
          s ≫ markedMapCurveMap
            (C.map ((Pseudofunctor.CoGrothendieck.ι M T).map θ.hom)) = a at(U,T,u)) ∧
      ∀ w : CoGrothendieck U,
        ((D.f.app ⟨op w.base⟩).toFunctor.obj w.fiber).down.as =
          a w ≫ target(Y,n,β,(tot.obj w)) := by
  intro M U π C tot pt' Q1 Qv Qpull Quniq Qexists Qeval
  refine Exists.intro (fun w => pt' w.base ((Pseudofunctor.CoGrothendieck.map D.proj).obj w).fiber
    w.fiber (Iso.refl _)) ?_
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro w
    exact Q1 w.base ((Pseudofunctor.CoGrothendieck.map D.proj).obj w).fiber w.fiber _
  · exact qrrFlowGRRSectionTransport D pt' Qv Qpull
  · intro T u u' θ hθ
    obtain ⟨e, he, hu⟩ := Quniq T (((D.proj).app ⟨op T⟩).toFunctor.obj u)
      (((D.proj).app ⟨op T⟩).toFunctor.obj u') θ u u' (Iso.refl _) (Iso.refl _) hθ
    refine ⟨e, ?_, fun e' he' => hu e' ?_⟩
    · simpa using he.symm
    · simp
      exact he'.symm
  · intro T m s hs
    obtain ⟨u, α, hα⟩ := Qexists T m s hs
    refine ⟨u, α, ?_⟩
    have hh := Qv T m _ α.hom u u (𝟙 u) α (Iso.refl _) (by simp)
    rw [hα] at hh
    exact hh
  · rintro ⟨T,u⟩
    exact Qeval T _ u (Iso.refl _)

/-- The universal stable map evaluates a section at its point of the family curve. -/
theorem qrrFlowGRRUniversalPoints {Y : SmoothProjectiveComplexVariety}
    {n : ℕ} {β : H₂(Y)} (U : StableMapUniversalCurve Y n β) :
    ∃ A : SectionStack (stableMapCurve Y n β) stableMapCurveBase stableMapCurve_isPullback
      (U := U.curve.toSchPseudofunctor) U.proj,
    ∀ w : CoGrothendieck U.curve.toSchPseudofunctor,
      pt (yoneda.obj Y.scheme) ((U.f.app ⟨op w.base⟩).toFunctor.obj w.fiber) =
        (A.point w).1 ≫ target(Y,n,β,((CoGrothendieck.map U.proj).obj w)) := by
  obtain ⟨s,hv,ha,hp,hu,hs,he⟩ := qrrFlowGRRPointLaws U
  obtain ⟨a,h₁,h₂,h₃,h₄,h₅⟩ := qrrFlowGRRPointsOfTransport U s hv ha hp hu hs he
  obtain ⟨A,hA⟩ := exists_sectionStack_of_points (stableMapCurve Y n β) stableMapCurveBase
    stableMapCurve_isPullback U.proj a (by
      intro w
      obtain ⟨e,he⟩ := h₁ w
      unfold stableMapCurveBase
      rw [← Category.assoc,he,eqToHom_trans,eqToHom_refl]) h₂ h₃ (by
        intro T m s hs
        refine h₄ T m s ⟨(stableMapFamily_base (Y := Y) (β := β) (n := n) (CoGrothendieck.mk T m)).symm,?_⟩
        unfold stableMapCurveBase at hs
        rw [← Category.assoc] at hs
        exact (cancel_mono (eqToHom (stableMapFamily_base (Y := Y) (β := β) (n := n) (CoGrothendieck.mk T m)))).mp
          (hs.trans (by rw [eqToHom_trans,eqToHom_refl])))
  refine ⟨A, fun w => ?_⟩
  rw [hA]
  exact h₅ w

/-- The same description of points after an arbitrary base change. -/
theorem qrrFlowGRRCurvePoints {Y : SmoothProjectiveComplexVariety}
    {n : ℕ} {β : H₂(Y)} {Q : StackOver (Spec (.of ℂ))}
    (f : StackOver.Hom Q (stableMapDMRealization Y n β)) (U : StableMapUniversalCurve Y n β) :
    let X := twoFibreProductStack f.left U.proj
    let p : StackInGroupoids.Hom X Q.X := TauCeti.Stack.twoFiberProduct.fst.{1,0} f.left U.proj
    let u : StackInGroupoids.Hom X U.curve := TauCeti.Stack.twoFiberProduct.snd.{1,0} f.left U.proj
    let F := CoGrothendieck.map f.left
    ∃ A : SectionStack (F ⋙ stableMapCurve Y n β) (fun z => stableMapCurveBase (F.obj z))
        (fun t => stableMapCurve_isPullback (F.map t)) (U := X.toSchPseudofunctor) p,
      ∀ w : CoGrothendieck X.toSchPseudofunctor,
        pt (yoneda.obj Y.scheme) (((u.vcomp U.f).app ⟨op w.base⟩).toFunctor.obj w.fiber) =
          (A.point w).1 ≫ target(Y,n,β,(F.obj ((CoGrothendieck.map p).obj w))) := by
  intro X p u F
  obtain ⟨A,ha⟩ := qrrFlowGRRUniversalPoints U
  obtain ⟨B,hb⟩ := exists_pulled_points f.left U.proj (stableMapCurve Y n β)
    stableMapCurveBase stableMapCurve_isPullback A
  refine ⟨B, ?_⟩
  rintro ⟨T,w⟩
  let t := (CoGrothendieck.ι (stableMapDMRealization Y n β).X.toSchPseudofunctor T).map w.iso.hom
  have he := (markedMapCurveMap_cartesian ((stableMapFamily Y n β).map t)).2.2
  refine (ha ⟨T,w.snd⟩).trans ?_
  have hp := hb T w
  rw [← hp, Category.assoc]
  exact congrArg (fun a => (B.point ⟨T,w⟩).1 ≫ a) he

end HodgeAtoms
