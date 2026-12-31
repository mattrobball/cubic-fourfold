module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_function_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen_properties
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.substackFunctionField

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

open IntegralSubstack

universe u

/-- Field-valued tests determine the residue-field evaluation on each reduced generic test. -/
@[blueprint "stack_coarse_generic_section_descends_on_substack_field_tests_pointwise"]
theorem coarseGenericSectionDescendsOnSubstack_fieldTests_pointwise
    {B : Scheme.{u}} [B.IsSeparated] [CompactSpace B] [IsLocallyNoetherian B]
    (X : StackOver B) (W : IntegralClosedSubstack X) (ξ : StackPoints X.X) :
    let c := selectedCoarseDenseAffineOpen X W
    let V := c.2.2.1
    letI : IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
    let i := (ClosedSubstack.inclusionOver X W.W).left
    ∀ (s : functionField X.X ξ) (f : substackFunctionField X W),
      (∀ (T : Scheme.{u}) (x : W.W.toStack.toSchPseudofunctor.obj (.mk (op T)))
        (hT : IsReduced T)
        (hx : ∀ t : T, StackPoints.ofObj ((i.app (.mk (op T))).toFunctor.obj x) t = ξ)
        (g : T ⟶ Spec V.functionField),
        IsSpecOfField T →
        c.2.2.2.1.app (op T) (g ≫ V.fromSpecStalk (genericPoint V)) =
          pt c.1.left.obj ((c.2.1.left.app (.mk (op T))).toFunctor.obj x) →
        s.1 ⟨⟨T, (i.app (.mk (op T))).toFunctor.obj x⟩, hT, hx⟩ =
          g.appTop ((Scheme.ΓSpecIso V.functionField).inv f)) →
      ∀ (T : Scheme.{u}) (x : W.W.toStack.toSchPseudofunctor.obj (.mk (op T)))
        (hT : IsReduced T)
        (hx : ∀ t : T, StackPoints.ofObj ((i.app (.mk (op T))).toFunctor.obj x) t = ξ)
        (g : T ⟶ Spec V.functionField),
        c.2.2.2.1.app (op T) (g ≫ V.fromSpecStalk (genericPoint V)) =
          pt c.1.left.obj ((c.2.1.left.app (.mk (op T))).toFunctor.obj x) →
        ∀ t : T,
          T.Γevaluation t (s.1 ⟨⟨T, (i.app (.mk (op T))).toFunctor.obj x⟩, hT, hx⟩) =
            T.Γevaluation t (g.appTop ((Scheme.ΓSpecIso V.functionField).inv f)) := by
  classical
  dsimp only
  intro s f hTests T x hT hx g hGeneric t
  let c := selectedCoarseDenseAffineOpen X W
  let V := c.2.2.1
  letI : IsIntegral V := (selectedCoarseDenseAffineOpen_properties X W).2.2
  let i : StackInGroupoids.Hom W.W.toStack X.X :=
    (ClosedSubstack.inclusionOver X W.W).left
  let Tt : Scheme.{u} := Spec (T.residueField t)
  let p : Tt ⟶ T := T.fromSpecResidueField t
  have hTtField : IsSpecOfField Tt := by
    exact ⟨T.residueField t, Field.toIsField _, ⟨Iso.refl _⟩⟩
  have hTtReduced : IsReduced Tt := by
    dsimp [Tt]
    infer_instance
  let xt := (W.W.toStack.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj x
  have hxt : ∀ z : Tt,
      StackPoints.ofObj ((i.app (.mk (op Tt))).toFunctor.obj xt) z = ξ := by
    intro z
    let L : Scheme.{u} := Spec (Tt.residueField z)
    let hL : IsSpecOfField L := ⟨Tt.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩
    let K : Scheme.{u} := Spec (T.residueField (p z))
    let hK : IsSpecOfField K := ⟨T.residueField (p z), Field.toIsField _, ⟨Iso.refl _⟩⟩
    let F := X.X.toSchPseudofunctor
    let q : L ⟶ Tt := Tt.fromSpecResidueField z
    let r : K ⟶ T := T.fromSpecResidueField (p z)
    let j := Spec.map (p.residueFieldMap z)
    let xL := (F.map q.op.toLoc).toFunctor.obj ((i.app (.mk (op Tt))).toFunctor.obj xt)
    let xK := (F.map r.op.toLoc).toFunctor.obj ((i.app (.mk (op T))).toFunctor.obj x)
    let a : StackFieldPoint X.X.toSchPseudofunctor := ⟨L, hL, xL⟩
    let b : StackFieldPoint X.X.toSchPseudofunctor := ⟨K, hK, xK⟩
    have hMk : StackPoints.mk a = StackPoints.mk b := by
      refine StackPoints.mk_eq_of_pullback_iso hL hK hL (𝟙 _) j ?_
      let xT := (i.app (.mk (op T))).toFunctor.obj x
      have hcomm : q ≫ p = j ≫ r := by
        exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField p z).symm
      exact
        (Cat.Hom.toNatIso (F.mapId (.mk (op L)))).app xL ≪≫
          (F.map q.op.toLoc).toFunctor.mapIso
            ((Cat.Hom.toNatIso (i.naturality p.op.toLoc)).app x) ≪≫
          (Cat.Hom.toNatIso (F.mapComp p.op.toLoc q.op.toLoc)).symm.app xT ≪≫
          eqToIso (congrArg (fun k => (F.map k.op.toLoc).toFunctor.obj xT) hcomm) ≪≫
          (Cat.Hom.toNatIso (F.mapComp r.op.toLoc j.op.toLoc)).app xT
    have hA : StackPoints.ofObj ((i.app (.mk (op Tt))).toFunctor.obj xt) z =
        StackPoints.mk a := by
      change (show StackPoints X.X from Quot.mk _ a) = StackPoints.mk a
      exact (StackPoints.mk_eq_quot_mk a).symm
    have hB : StackPoints.ofObj ((i.app (.mk (op T))).toFunctor.obj x) (p z) =
        StackPoints.mk b := by
      change (show StackPoints X.X from Quot.mk _ b) = StackPoints.mk b
      exact (StackPoints.mk_eq_quot_mk b).symm
    exact hA.trans (hMk.trans (hB.symm.trans (hx (p z))))
  have hGenericTt :
      c.2.2.2.1.app (op Tt) (p ≫ g ≫ V.fromSpecStalk (genericPoint V)) =
        pt c.1.left.obj ((c.2.1.left.app (.mk (op Tt))).toFunctor.obj xt) := by
    let M := c.1.left.obj
    let y := (c.2.1.left.app (.mk (op T))).toFunctor.obj x
    let q : T ⟶ V := g ≫ V.fromSpecStalk (genericPoint V)
    have hPt :
        pt M ((c.2.1.left.app (.mk (op Tt))).toFunctor.obj xt) =
          pt M (((CategoryTheory.Pseudofunctor.ofPresheaf M).map p.op.toLoc).toFunctor.obj y) := by
      exact HodgeAtoms.Stack.hom_eq M
        ((Cat.Hom.toNatIso (c.2.1.left.naturality p.op.toLoc)).hom.app x)
    calc
      c.2.2.2.1.app (op Tt) (p ≫ g ≫ V.fromSpecStalk (genericPoint V)) =
          M.map p.op (c.2.2.2.1.app (op T) (g ≫ V.fromSpecStalk (genericPoint V))) := by
        simpa [M, q] using
          (CategoryTheory.NatTrans.naturality_apply c.2.2.2.1 p.op q)
      _ = M.map p.op (pt M y) := by rw [hGeneric]
      _ = pt M (((CategoryTheory.Pseudofunctor.ofPresheaf M).map p.op.toLoc).toFunctor.obj y) :=
        (HodgeAtoms.Stack.pt_map M p y).symm
      _ = pt M ((c.2.1.left.app (.mk (op Tt))).toFunctor.obj xt) := hPt.symm
  have hTestsTt := hTests Tt xt hTtReduced hxt (p ≫ g) hTtField hGenericTt
  let z : Tt := genericPoint Tt
  have hpt : p z = t := by
    change (T.fromSpecResidueField t) z = t
    exact Scheme.fromSpecResidueField_apply t z
  let a := s.1 ⟨⟨T, (i.app (.mk (op T))).toFunctor.obj x⟩, hT, hx⟩
  let b := g.appTop ((Scheme.ΓSpecIso V.functionField).inv f)
  have hCompat :
      s.1 ⟨⟨Tt, (i.app (.mk (op Tt))).toFunctor.obj xt⟩, hTtReduced, hxt⟩ = p.appTop a := by
    let aPair : {a : (T : Scheme.{u}) × X.X.toSchPseudofunctor.obj (.mk (op T)) //
        IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ} :=
      ⟨⟨T, (i.app (.mk (op T))).toFunctor.obj x⟩, hT, hx⟩
    let bPair : {a : (T : Scheme.{u}) × X.X.toSchPseudofunctor.obj (.mk (op T)) //
        IsReduced a.1 ∧ ∀ t : a.1, StackPoints.ofObj a.2 t = ξ} :=
      ⟨⟨Tt, (i.app (.mk (op Tt))).toFunctor.obj xt⟩, hTtReduced, hxt⟩
    have hNat := (Cat.Hom.toNatIso (i.naturality p.op.toLoc)).app x
    have hCompatIso : bPair.1.2 ≅
        (X.X.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj aPair.1.2 := by
      simpa only [aPair, bPair, xt, ClosedSubstack.toStackOver, StackOver.toOver,
        Over.mk_left, Cat.Hom.comp_toFunctor, Functor.comp_obj] using hNat
    exact s.2 aPair bPair p ⟨hCompatIso⟩
  have hGlobal : Tt.Γevaluation z (p.appTop a) = Tt.Γevaluation z (p.appTop b) := by
    calc
      Tt.Γevaluation z (p.appTop a) =
          Tt.Γevaluation z (s.1 ⟨⟨Tt, (i.app (.mk (op Tt))).toFunctor.obj xt⟩,
            hTtReduced, hxt⟩) := by rw [← hCompat]
      _ = Tt.Γevaluation z ((p ≫ g).appTop ((Scheme.ΓSpecIso V.functionField).inv f)) :=
        congrArg (Tt.Γevaluation z) hTestsTt
      _ = Tt.Γevaluation z (p.appTop b) := by
        change Tt.Γevaluation z ((p ≫ g).appTop ((Scheme.ΓSpecIso V.functionField).inv f)) =
          Tt.Γevaluation z
            (p.appTop (g.appTop ((Scheme.ΓSpecIso V.functionField).inv f)))
        rw [Scheme.Hom.comp_appTop, CategoryTheory.comp_apply]
  have hEvalA :
      p.residueFieldMap z (T.Γevaluation (p z) a) = Tt.Γevaluation z (p.appTop a) :=
    Scheme.Γevaluation_naturality_apply p z a
  have hEvalB :
      p.residueFieldMap z (T.Γevaluation (p z) b) = Tt.Γevaluation z (p.appTop b) :=
    Scheme.Γevaluation_naturality_apply p z b
  have hEvalAtPz : T.Γevaluation (p z) a = T.Γevaluation (p z) b := by
    apply (p.residueFieldMap z).hom.injective
    calc
      p.residueFieldMap z (T.Γevaluation (p z) a) = Tt.Γevaluation z (p.appTop a) := hEvalA
      _ = Tt.Γevaluation z (p.appTop b) := hGlobal
      _ = p.residueFieldMap z (T.Γevaluation (p z) b) := hEvalB.symm
  have hEval :
      T.Γevaluation t (s.1 ⟨⟨T, (i.app (.mk (op T))).toFunctor.obj x⟩, hT, hx⟩) =
        T.Γevaluation t (g.appTop ((Scheme.ΓSpecIso V.functionField).inv f)) := by
    rw [hpt] at hEvalAtPz
    exact hEvalAtPz
  exact hEval

end HodgeAtoms.Stack
