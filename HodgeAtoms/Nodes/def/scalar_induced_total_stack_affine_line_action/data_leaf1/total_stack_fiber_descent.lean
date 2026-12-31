module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
import TauCeti.CategoryTheory.Sites.Descent.DescentData
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_fiber_kf
import HodgeAtoms.Nodes.def.scalar_induced_total_stack_affine_line_action.data_leaf1.total_stack_fiber_pullHom_w0

public section

open CategoryTheory Opposite Pseudofunctor
open Pseudofunctor.CoGrothendieck (ι cartesianLift)

namespace HodgeAtoms.Stack

universe vc uc v u

/-- The fibre component descends uniquely in the fibre prestack. -/
@[blueprint "total_stack_fiber_descent"]
theorem totalStack_fiberDescent {C : Type uc} [Category.{vc, uc} C]
    (K : GrothendieckTopology C)
    (X : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{v, u})
    (P : Pseudofunctor (LocallyDiscrete X.CoGrothendieckᵒᵖ) Cat.{v, u})
    (hP : P.IsPrestack ((Pseudofunctor.CoGrothendieck.forget X).inducedTopology K))
    {S : C} (R : Sieve S) (hR : R ∈ K S)
    (E E' : (totalStack P).obj ⟨op S⟩)
    (φ : ((totalStack P).toDescentData (fun f : R.arrows.category => f.obj.hom)).obj E ⟶
      ((totalStack P).toDescentData (fun f : R.arrows.category => f.obj.hom)).obj E')
    (a : E.base ⟶ E'.base)
    (ha : ∀ f : R.arrows.category,
      (X.map f.obj.hom.op.toLoc).toFunctor.map a = (φ.hom f).base)
    (hCover : Sieve.generate (Presieve.ofArrows
        (fun f : R.arrows.category =>
          Pseudofunctor.CoGrothendieck.domainCartesianLift E.base f.obj.hom)
        (fun f : R.arrows.category => cartesianLift (F := X) E.base f.obj.hom)) ∈
      ((Pseudofunctor.CoGrothendieck.forget X).inducedTopology K) ⟨S, E.base⟩) :
    ∃! μ : E.fiber ⟶ (P.map ((ι X S).map a).op.toLoc).toFunctor.obj E'.fiber,
      ∀ f : R.arrows.category,
        (P.map (cartesianLift (F := X) E.base f.obj.hom).op.toLoc).toFunctor.map μ =
          (φ.hom f).fiber ≫ (eqToHom (congrArg (fun u =>
              (P.map ((ι X f.obj.left).map u).op.toLoc).toFunctor.obj
                ((P.map (cartesianLift (F := X) E'.base f.obj.hom).op.toLoc).toFunctor.obj E'.fiber)) (ha f).symm) ≫
            ((pbComp (cartesianLift (F := X) E.base f.obj.hom) ((ι X S).map a) E'.fiber).symm.trans
              ((eqToIso (congrArg (fun w => (P.map w.op.toLoc).toFunctor.obj E'.fiber)
                (cartesianLift_comp_ι_map f.obj.hom a))).trans
                (pbComp ((ι X f.obj.left).map
                  ((X.map f.obj.hom.op.toLoc).toFunctor.map a))
                  (cartesianLift (F := X) E'.base f.obj.hom) E'.fiber))).inv) := by
  classical
  let Y : X.CoGrothendieck := ⟨S, E.base⟩
  let M : ↑(P.obj ⟨op Y⟩) := E.fiber
  let N : ↑(P.obj ⟨op Y⟩) :=
    (P.map ((ι X S).map a).op.toLoc).toFunctor.obj E'.fiber
  let Xcov : R.arrows.category → X.CoGrothendieck :=
    fun f => Pseudofunctor.CoGrothendieck.domainCartesianLift E.base f.obj.hom
  let fcov : ∀ f : R.arrows.category, Xcov f ⟶ Y :=
    fun f => cartesianLift (F := X) E.base f.obj.hom
  haveI : P.IsPrestack ((Pseudofunctor.CoGrothendieck.forget X).inducedTopology K) := hP
  have hPre : P.IsPrestackFor (Presieve.ofArrows Xcov fcov) :=
    P.isPrestackFor _ hCover
  obtain ⟨Ff⟩ := (P.isPrestackFor_ofArrows_iff fcov).mp hPre
  let T : ∀ f : R.arrows.category,
      (P.map ((ι X f.obj.left).map (φ.hom f).base).op.toLoc).toFunctor.obj
          ((P.map (cartesianLift (F := X) E'.base f.obj.hom).op.toLoc).toFunctor.obj E'.fiber)
        ⟶
        (P.map ((ι X f.obj.left).map
          ((X.map f.obj.hom.op.toLoc).toFunctor.map a)).op.toLoc).toFunctor.obj
          ((P.map (cartesianLift (F := X) E'.base f.obj.hom).op.toLoc).toFunctor.obj E'.fiber) :=
    fun f => eqToHom (congrArg (fun u =>
      (P.map ((ι X f.obj.left).map u).op.toLoc).toFunctor.obj
        ((P.map (cartesianLift (F := X) E'.base f.obj.hom).op.toLoc).toFunctor.obj E'.fiber)) (ha f).symm)
  let I : ∀ f : R.arrows.category,
      (P.map (fcov f).op.toLoc).toFunctor.obj N ≅
        (P.map ((ι X f.obj.left).map
          ((X.map f.obj.hom.op.toLoc).toFunctor.map a)).op.toLoc).toFunctor.obj
          ((P.map (cartesianLift (F := X) E'.base f.obj.hom).op.toLoc).toFunctor.obj E'.fiber) :=
    fun f => (pbComp (fcov f) ((ι X S).map a) E'.fiber).symm.trans
      ((eqToIso (congrArg (fun w => (P.map w.op.toLoc).toFunctor.obj E'.fiber)
        (cartesianLift_comp_ι_map f.obj.hom a))).trans
        (pbComp ((ι X f.obj.left).map
          ((X.map f.obj.hom.op.toLoc).toFunctor.map a))
          (cartesianLift (F := X) E'.base f.obj.hom) E'.fiber))
  let s : ∀ f : R.arrows.category,
      (P.map (fcov f).op.toLoc).toFunctor.obj M ⟶
        (P.map (fcov f).op.toLoc).toFunctor.obj N :=
    fun f => (φ.hom f).fiber ≫ (T f ≫ (I f).inv)
  let SHom : ((P.toDescentData fcov).obj M ⟶ (P.toDescentData fcov).obj N) :=
    { hom := s
      comm := by
        intro Yc q i₁ i₂ f₁ f₂ hf₁ hf₂
        have hq1 : f₁.base ≫ i₁.obj.hom = q.base := by
          have h := congrArg (Pseudofunctor.CoGrothendieck.forget X).map hf₁
          simp only [Pseudofunctor.CoGrothendieck.forget_map,
            Pseudofunctor.CoGrothendieck.categoryStruct_comp_base] at h
          have hb : (fcov i₁).base = i₁.obj.hom := rfl
          rw [hb] at h
          exact h
        have hq2 : f₂.base ≫ i₂.obj.hom = q.base := by
          have h := congrArg (Pseudofunctor.CoGrothendieck.forget X).map hf₂
          simp only [Pseudofunctor.CoGrothendieck.forget_map,
            Pseudofunctor.CoGrothendieck.categoryStruct_comp_base] at h
          have hb : (fcov i₂).base = i₂.obj.hom := rfl
          rw [hb] at h
          exact h
        have hφ := φ.comm q.base f₁.base f₂.base hq1 hq2
        have hfiber := Pseudofunctor.CoGrothendieck.Hom.congr hφ
        have hcart : ∀ {S' S : C} (b : X.obj ⟨op S⟩) (u : S' ⟶ S)
            (a' : X.CoGrothendieck) (g : a'.base ⟶ S') (φ' : a' ⟶ ⟨S, b⟩)
            [CategoryTheory.Functor.IsHomLift
              ((Pseudofunctor.CoGrothendieck.forget X)) (g ≫ u) φ'],
            Pseudofunctor.CoGrothendieck.homCartesianLift u g φ' ≫
              cartesianLift (F := X) b u = φ' := by
          intro S' S b u a' g φ' hφ'
          refine Pseudofunctor.CoGrothendieck.Hom.ext _ _
            (by
              have hbase : g ≫ u = φ'.base := by
                have hfac := CategoryTheory.IsHomLift.fac (Pseudofunctor.CoGrothendieck.forget X) (g ≫ u) φ'
                change g ≫ u = 𝟙 _ ≫ φ'.base ≫ 𝟙 _ at hfac
                rwa [Category.id_comp, Category.comp_id] at hfac
              simp [Pseudofunctor.CoGrothendieck.categoryStruct_comp_base, hbase])
            (by simp [← Cat.Hom₂.comp_app])
        -- instances of hcart
        have hlift_f1 : CategoryTheory.Functor.IsHomLift
            ((Pseudofunctor.CoGrothendieck.forget X)) ((𝟙 Yc.base) ≫ f₁.base) f₁ := by
          simp only [Category.id_comp]
          have h : (Pseudofunctor.CoGrothendieck.forget X).map f₁ = f₁.base := rfl
          rw [← h]
          exact .map f₁
        have hlift_f2 : CategoryTheory.Functor.IsHomLift
            ((Pseudofunctor.CoGrothendieck.forget X)) ((𝟙 Yc.base) ≫ f₂.base) f₂ := by
          simp only [Category.id_comp]
          have h : (Pseudofunctor.CoGrothendieck.forget X).map f₂ = f₂.base := rfl
          rw [← h]
          exact .map f₂
        have hlift_q : CategoryTheory.Functor.IsHomLift
            ((Pseudofunctor.CoGrothendieck.forget X)) ((𝟙 Yc.base) ≫ q.base) q := by
          simp only [Category.id_comp]
          have h : (Pseudofunctor.CoGrothendieck.forget X).map q = q.base := rfl
          rw [← h]
          exact .map q
        haveI := hlift_f1
        haveI := hlift_f2
        haveI := hlift_q
        let W0 : X.CoGrothendieck := Pseudofunctor.CoGrothendieck.domainCartesianLift E.base q.base
        let h : W0 ⟶ Y := cartesianLift (F := X) E.base q.base
        have hlift_h : CategoryTheory.Functor.IsHomLift
            ((Pseudofunctor.CoGrothendieck.forget X)) q.base h := by
          have hb : h.base = q.base := rfl
          rw [← hb]
          exact .map h
        have hlift_h1 : CategoryTheory.Functor.IsHomLift
            ((Pseudofunctor.CoGrothendieck.forget X)) (f₁.base ≫ i₁.obj.hom) h := by
          rw [hq1]
          exact hlift_h
        have hlift_h2 : CategoryTheory.Functor.IsHomLift
            ((Pseudofunctor.CoGrothendieck.forget X)) (f₂.base ≫ i₂.obj.hom) h := by
          rw [hq2]
          exact hlift_h
        haveI := hlift_h
        haveI := hlift_h1
        haveI := hlift_h2
        let k : Yc ⟶ W0 := Pseudofunctor.CoGrothendieck.homCartesianLift q.base (𝟙 Yc.base) q
        let h₁ : W0 ⟶ Xcov i₁ := Pseudofunctor.CoGrothendieck.homCartesianLift i₁.obj.hom f₁.base h
        let h₂ : W0 ⟶ Xcov i₂ := Pseudofunctor.CoGrothendieck.homCartesianLift i₂.obj.hom f₂.base h
        have hqeq : q = k ≫ h := (hcart (b := E.base) (u := q.base) (a' := Yc) (g := 𝟙 Yc.base) (φ' := q)).symm
        have hh1 : h₁ ≫ fcov i₁ = h := hcart (b := E.base) (u := i₁.obj.hom) (a' := W0) (g := f₁.base) (φ' := h)
        have hh2 : h₂ ≫ fcov i₂ = h := hcart (b := E.base) (u := i₂.obj.hom) (a' := W0) (g := f₂.base) (φ' := h)
        have hf₁fiber := Pseudofunctor.CoGrothendieck.Hom.congr hf₁
        have hf₂fiber := Pseudofunctor.CoGrothendieck.Hom.congr hf₂
        have hkf1 : f₁ = k ≫ h₁ :=
          total_stack_fiber_kf (X := X) (b := E.base) (u := i₁.obj.hom) (Yc := Yc) (q := q)
            (f := f₁) (hf := hf₁) (hbase := hq1)
        have hkf2 : f₂ = k ≫ h₂ :=
          total_stack_fiber_kf (X := X) (b := E.base) (u := i₂.obj.hom) (Yc := Yc) (q := q)
            (f := f₂) (hf := hf₂) (hbase := hq2)
        have hpullW0 : Pseudofunctor.LocallyDiscreteOpToCat.pullHom (s i₁) h₁ h h hh1 hh1 =
            Pseudofunctor.LocallyDiscreteOpToCat.pullHom (s i₂) h₂ h h hh2 hh2 :=
          total_stack_fiber_pullHom_w0 (K := K) (X := X) (P := P) (R := R) (hR := hR) (E := E) (E' := E')
            (φ := φ) (a := a) (ha := ha) (Yc := Yc) (q := q) (i₁ := i₁) (i₂ := i₂) (f₁ := f₁) (f₂ := f₂)
            (hf₁ := hf₁) (hf₂ := hf₂) (T := T) (hT := fun f => rfl) (I := I) (hI := fun f => rfl)
            (s := s) (hs := fun f => rfl) (h := h) (hh := rfl) (h₁ := h₁) (h₂ := h₂) (hh1 := hh1) (hh2 := hh2)
        have hpull : Pseudofunctor.LocallyDiscreteOpToCat.pullHom (s i₁) f₁ q q hf₁ hf₁ =
            Pseudofunctor.LocallyDiscreteOpToCat.pullHom (s i₂) f₂ q q hf₂ hf₂ := by
          have e1' := Pseudofunctor.LocallyDiscreteOpToCat.pullHom_pullHom (s i₁) h₁ h h
            k q q hh1 hh1 (by rw [hqeq]) (by rw [hqeq])
          simp only [← hkf1] at e1'
          have e1 : Pseudofunctor.LocallyDiscreteOpToCat.pullHom (s i₁) f₁ q q hf₁ hf₁ =
              Pseudofunctor.LocallyDiscreteOpToCat.pullHom
                (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (s i₁) h₁ h h hh1 hh1) k q q
                (by rw [hqeq]) (by rw [hqeq]) := e1'.symm
          have e2' := Pseudofunctor.LocallyDiscreteOpToCat.pullHom_pullHom (s i₂) h₂ h h
            k q q hh2 hh2 (by rw [hqeq]) (by rw [hqeq])
          simp only [← hkf2] at e2'
          have e2 : Pseudofunctor.LocallyDiscreteOpToCat.pullHom (s i₂) f₂ q q hf₂ hf₂ =
              Pseudofunctor.LocallyDiscreteOpToCat.pullHom
                (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (s i₂) h₂ h h hh2 hh2) k q q
                (by rw [hqeq]) (by rw [hqeq]) := e2'.symm
          rw [e1, e2, hpullW0]
        have hL : (P.compIso (fcov i₁).op f₁.op q.op (by rw [← op_comp, hf₁]) M).hom ≫
              ((P.map f₁.op.toLoc).toFunctor.map (s i₁) ≫
              ((P.toDescentData fcov).obj N).hom q f₁ f₂ hf₁ hf₂) ≫
              (P.compIso (fcov i₂).op f₂.op q.op (by rw [← op_comp, hf₂]) N).inv =
            Pseudofunctor.LocallyDiscreteOpToCat.pullHom (s i₁) f₁ q q hf₁ hf₁ := by
          calc (P.compIso (fcov i₁).op f₁.op q.op (by rw [← op_comp, hf₁]) M).hom ≫
                ((P.map f₁.op.toLoc).toFunctor.map (s i₁) ≫
                ((P.toDescentData fcov).obj N).hom q f₁ f₂ hf₁ hf₂) ≫
                (P.compIso (fcov i₂).op f₂.op q.op (by rw [← op_comp, hf₂]) N).inv
              = (P.compIso (fcov i₁).op f₁.op q.op (by rw [← op_comp, hf₁]) M).hom ≫
                (P.map f₁.op.toLoc).toFunctor.map (s i₁) ≫
                (P.compIso (fcov i₁).op f₁.op q.op (by rw [← op_comp, hf₁]) N).inv := by
                  show (P.compIso (fcov i₁).op f₁.op q.op (by rw [← op_comp, hf₁]) M).hom ≫
                    ((P.map f₁.op.toLoc).toFunctor.map (s i₁) ≫
                    ((P.compIso (fcov i₁).op f₁.op q.op (by rw [← op_comp, hf₁]) N).inv ≫
                      (P.compIso (fcov i₂).op f₂.op q.op (by rw [← op_comp, hf₂]) N).hom)) ≫
                    (P.compIso (fcov i₂).op f₂.op q.op (by rw [← op_comp, hf₂]) N).inv =
                    (P.compIso (fcov i₁).op f₁.op q.op (by rw [← op_comp, hf₁]) M).hom ≫
                    (P.map f₁.op.toLoc).toFunctor.map (s i₁) ≫
                    (P.compIso (fcov i₁).op f₁.op q.op (by rw [← op_comp, hf₁]) N).inv
                  rw [Category.assoc, Category.assoc,
                    Iso.hom_inv_id (P.compIso (fcov i₂).op f₂.op q.op (by rw [← op_comp, hf₂]) N),
                    Category.comp_id]
              _ = Pseudofunctor.LocallyDiscreteOpToCat.pullHom (s i₁) f₁ q q hf₁ hf₁ :=
                  (Pseudofunctor.pullHom_eq_compIso (s i₁) f₁ q q hf₁ hf₁).symm
        have hR : (P.compIso (fcov i₁).op f₁.op q.op (by rw [← op_comp, hf₁]) M).hom ≫
              (((P.toDescentData fcov).obj M).hom q f₁ f₂ hf₁ hf₂ ≫
              (P.map f₂.op.toLoc).toFunctor.map (s i₂)) ≫
              (P.compIso (fcov i₂).op f₂.op q.op (by rw [← op_comp, hf₂]) N).inv =
            Pseudofunctor.LocallyDiscreteOpToCat.pullHom (s i₂) f₂ q q hf₂ hf₂ := by
          calc (P.compIso (fcov i₁).op f₁.op q.op (by rw [← op_comp, hf₁]) M).hom ≫
                (((P.toDescentData fcov).obj M).hom q f₁ f₂ hf₁ hf₂ ≫
                (P.map f₂.op.toLoc).toFunctor.map (s i₂)) ≫
                (P.compIso (fcov i₂).op f₂.op q.op (by rw [← op_comp, hf₂]) N).inv
              = (P.compIso (fcov i₂).op f₂.op q.op (by rw [← op_comp, hf₂]) M).hom ≫
                (P.map f₂.op.toLoc).toFunctor.map (s i₂) ≫
                (P.compIso (fcov i₂).op f₂.op q.op (by rw [← op_comp, hf₂]) N).inv := by
                  show (P.compIso (fcov i₁).op f₁.op q.op (by rw [← op_comp, hf₁]) M).hom ≫
                    (((P.compIso (fcov i₁).op f₁.op q.op (by rw [← op_comp, hf₁]) M).inv ≫
                    (P.compIso (fcov i₂).op f₂.op q.op (by rw [← op_comp, hf₂]) M).hom) ≫
                    (P.map f₂.op.toLoc).toFunctor.map (s i₂)) ≫
                    (P.compIso (fcov i₂).op f₂.op q.op (by rw [← op_comp, hf₂]) N).inv =
                    (P.compIso (fcov i₂).op f₂.op q.op (by rw [← op_comp, hf₂]) M).hom ≫
                    (P.map f₂.op.toLoc).toFunctor.map (s i₂) ≫
                    (P.compIso (fcov i₂).op f₂.op q.op (by rw [← op_comp, hf₂]) N).inv
                  simp only [Category.assoc]
                  rw [Iso.hom_inv_id_assoc]
              _ = Pseudofunctor.LocallyDiscreteOpToCat.pullHom (s i₂) f₂ q q hf₂ hf₂ :=
                  (Pseudofunctor.pullHom_eq_compIso (s i₂) f₂ q q hf₂ hf₂).symm
        have hstep : (P.compIso (fcov i₁).op f₁.op q.op (by rw [← op_comp, hf₁]) M).hom ≫
              ((P.map f₁.op.toLoc).toFunctor.map (s i₁) ≫
              ((P.toDescentData fcov).obj N).hom q f₁ f₂ hf₁ hf₂) ≫
              (P.compIso (fcov i₂).op f₂.op q.op (by rw [← op_comp, hf₂]) N).inv =
            (P.compIso (fcov i₁).op f₁.op q.op (by rw [← op_comp, hf₁]) M).hom ≫
              (((P.toDescentData fcov).obj M).hom q f₁ f₂ hf₁ hf₂ ≫
              (P.map f₂.op.toLoc).toFunctor.map (s i₂)) ≫
              (P.compIso (fcov i₂).op f₂.op q.op (by rw [← op_comp, hf₂]) N).inv := by
          rw [hL, hR, hpull]
        have h2 := (cancel_epi (P.compIso (fcov i₁).op f₁.op q.op (by rw [← op_comp, hf₁]) M).hom).mp hstep
        exact (cancel_mono (P.compIso (fcov i₂).op f₂.op q.op (by rw [← op_comp, hf₂]) N).inv).mp h2 }
  let μ : M ⟶ N := Ff.preimage SHom
  have hμ : ∀ f : R.arrows.category,
      (P.map (fcov f).op.toLoc).toFunctor.map μ = s f := by
    intro f
    have h := Ff.map_preimage SHom
    exact congrArg (fun ψ => ψ.hom f) h
  have hμuniq : ∀ μ' : M ⟶ N,
      (∀ f : R.arrows.category,
        (P.map (fcov f).op.toLoc).toFunctor.map μ' = s f) → μ' = μ := by
    intro μ' h'
    have hSHom' : SHom = (P.toDescentData fcov).map μ' := by
      refine Pseudofunctor.DescentData.hom_ext fun f => ?_
      show s f = _
      rw [Pseudofunctor.toDescentData_map_hom, h' f]
    have h1 : Ff.preimage ((P.toDescentData fcov).map μ') = μ' := Ff.preimage_map μ'
    rw [← hSHom'] at h1
    exact h1.symm
  exact ⟨μ, hμ, hμuniq⟩

end HodgeAtoms.Stack
