module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.prestable_theory
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_class_unique_predicate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_class_unique_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.glued_class_unique_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.square_witness_iso
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.slice_inclusion_iso
import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section
open CategoryTheory CategoryTheory.Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

attribute [local instance] degreeStableMapProperty_isClosed


/-- Transporting a comparison cell along the inverse of a bicategorical equivalence:
if `p ≫ f ≅ t` and `p' ≫ E.hom ≅ t'` for an equivalence `E` with `E.hom = f'`, and
`p ≅ p'`, then `t' ≫ (E.inv ≫ f) ≅ t`. -/
theorem nonempty_iso_vcomp_equivInv_comp {F G G' H : SchPseudofunctor.{0}} (E : G ≌ G')
    {p p' : F ⟶ G} {f : G ⟶ H} {f' : G ⟶ G'} {t : F ⟶ H} {t' : F ⟶ G'}
    (hE : E.hom = f') (ep : p ≅ p')
    (hc : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := F) (G := H)) (p.vcomp f) t)
    (hc' : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := F) (G := G'))
      (p'.vcomp f') t') :
    Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory (F := F) (G := H))
      (t'.vcomp (E.inv ≫ f)) t) := by
  subst hE
  exact ⟨(Pseudofunctor.StrongTrans.associator t' E.inv f).symm ≪≫
    Bicategory.whiskerRightIso (Bicategory.whiskerRightIso hc'.symm E.inv) f ≪≫
    Bicategory.whiskerRightIso (Pseudofunctor.StrongTrans.associator _ _ _) f ≪≫
    Bicategory.whiskerRightIso (Bicategory.whiskerLeftIso p' E.unit.symm) f ≪≫
    Bicategory.whiskerRightIso (Pseudofunctor.StrongTrans.rightUnitor p') f ≪≫
    Bicategory.whiskerRightIso ep.symm f ≪≫ hc⟩

/-- Transporting a curve comparison cell along the inverses of two bicategorical
equivalences: if `q ≫ f ≅ g ≫ t` and `q' ≫ E.hom ≅ E₂.hom ≫ s` for equivalences
`E`, `E₂` with `E.hom = f'`, `E₂.hom = g'`, and `q ≅ q'`, then
`s ≫ (E.inv ≫ f) ≅ (E₂.inv ≫ g) ≫ t`. -/
theorem nonempty_iso_curve_vcomp_equivInv {C₀ C' C M₀ M' M : SchPseudofunctor.{0}}
    (E₂ : C₀ ≌ C') (E : M₀ ≌ M')
    {q q' : C₀ ⟶ M₀} {f : M₀ ⟶ M} {f' : M₀ ⟶ M'} {g : C₀ ⟶ C} {g' : C₀ ⟶ C'}
    {s : C' ⟶ M'} {t : C ⟶ M}
    (hE₂ : E₂.hom = g') (hE : E.hom = f')
    (hc : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := C₀) (G := M))
      (q.vcomp f) (g.vcomp t))
    (hc' : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := C₀) (G := M'))
      (q'.vcomp f') (g'.vcomp s))
    (eq : q ≅ q') :
    Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory (F := C') (G := M))
      (s.vcomp (E.inv ≫ f)) ((E₂.inv ≫ g).vcomp t)) := by
  subst hE₂
  subst hE
  exact ⟨Bicategory.whiskerRightIso ((Pseudofunctor.StrongTrans.leftUnitor s).symm ≪≫
        Bicategory.whiskerRightIso E₂.counit.symm s ≪≫
        Pseudofunctor.StrongTrans.associator E₂.inv E₂.hom s ≪≫
        Bicategory.whiskerLeftIso E₂.inv hc'.symm) (E.inv ≫ f) ≪≫
      Pseudofunctor.StrongTrans.associator E₂.inv (q'.vcomp E.hom) (E.inv ≫ f) ≪≫
      Bicategory.whiskerLeftIso E₂.inv
        (Pseudofunctor.StrongTrans.associator (q'.vcomp E.hom) E.inv f).symm ≪≫
      Bicategory.whiskerLeftIso E₂.inv
        (Bicategory.whiskerRightIso (Pseudofunctor.StrongTrans.associator _ _ _) f) ≪≫
      Bicategory.whiskerLeftIso E₂.inv
        (Bicategory.whiskerRightIso (Bicategory.whiskerLeftIso q' E.unit.symm) f) ≪≫
      Bicategory.whiskerLeftIso E₂.inv
        (Bicategory.whiskerRightIso (Pseudofunctor.StrongTrans.rightUnitor q') f) ≪≫
      Bicategory.whiskerLeftIso E₂.inv (Bicategory.whiskerRightIso eq.symm f) ≪≫
      Bicategory.whiskerLeftIso E₂.inv hc ≪≫
      (Pseudofunctor.StrongTrans.associator E₂.inv g t).symm⟩

/-- Transporting an equality of structure maps along the inverse of a bicategorical
equivalence: if `g ≫ h = hh`, `hh = hh'` and `g' ≫ h' = hh'` for an equivalence
`E₂` with `E₂.hom = g'`, then `(E₂.inv ≫ g) ≫ h ≅ h'`. -/
theorem nonempty_iso_vcomp_equivInv_of_eq {C₀ C' C S' : SchPseudofunctor.{0}}
    (E₂ : C₀ ≌ C')
    {g : C₀ ⟶ C} {g' : C₀ ⟶ C'} {h : C ⟶ S'} {h' : C' ⟶ S'} {hh hh' : C₀ ⟶ S'}
    (hE₂ : E₂.hom = g') (hgh : g.vcomp h = hh) (hhB : hh = hh') (hgh' : g'.vcomp h' = hh') :
    Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory (F := C') (G := S'))
      ((E₂.inv ≫ g).vcomp h) h') := by
  subst hE₂
  exact ⟨Pseudofunctor.StrongTrans.associator E₂.inv g h ≪≫
    eqToIso (congrArg (Pseudofunctor.StrongTrans.vcomp E₂.inv) hgh) ≪≫
    eqToIso (congrArg (Pseudofunctor.StrongTrans.vcomp E₂.inv) hhB) ≪≫
    eqToIso (congrArg (Pseudofunctor.StrongTrans.vcomp E₂.inv) hgh'.symm) ≪≫
    (Pseudofunctor.StrongTrans.associator E₂.inv E₂.hom h').symm ≪≫
    Bicategory.whiskerRightIso E₂.counit h' ≪≫
    Pseudofunctor.StrongTrans.leftUnitor h'⟩

/-- Two prestable theories for the same `(Y, n, β)` have equivalent bases and curves:
there is a stack-over equivalence of bases and a fibrewise equivalence of universal
curves intertwining the projections and structure maps. -/
theorem exists_prestableTheory_equiv {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (T T' : PrestableTheory Y n β) :
    ∃ (e : StackOver.Hom T'.base T.base) (g : StackInGroupoids.Hom T'.C T.C),
      e.left.IsFiberwiseEquiv ∧ g.IsFiberwiseEquiv ∧
      Nonempty (Cell((stableMapDMRealization Y n β).X, T.B; T'.p.vcomp e.left, T.p)) ∧
      Nonempty (Cell(T'.C, T.B; T'.q.vcomp e.left, g.vcomp T.q)) ∧
      Nonempty (Cell(T'.C, schemeStack (Spec (.of ℂ)); g.vcomp T.theory.h, T'.theory.h)) := by
  -- Unpack the universal squares of the two theories with their comparison predicates.
  refine Exists.elim (prestableTheoryPredicate_unpack T) fun hBG h =>
    Exists.elim h fun hBS h => Exists.elim h fun hCG h => Exists.elim h fun hCS h =>
    Exists.elim h fun p₀ h => Exists.elim h fun mp h => Exists.elim h fun iM h =>
    Exists.elim h fun iB h => Exists.elim h fun iC h => Exists.elim h fun p h =>
    Exists.elim h fun q h => Exists.elim h fun ip h => Exists.elim h fun iq h =>
    Exists.elim h fun hiM h => Exists.elim h fun hiB h => Exists.elim h fun hiC h =>
    Exists.elim h fun f h => Exists.elim h fun g h => Exists.elim h fun bB h =>
    Exists.elim h fun hB h => Exists.elim h fun hC h => ?_
  refine Exists.elim (prestableTheoryPredicate_unpack T') fun hBG' h' =>
    Exists.elim h' fun hBS' h' => Exists.elim h' fun hCG' h' =>
    Exists.elim h' fun hCS' h' => Exists.elim h' fun p₀' h' =>
    Exists.elim h' fun mp' h' => Exists.elim h' fun iM' h' =>
    Exists.elim h' fun iB' h' => Exists.elim h' fun iC' h' =>
    Exists.elim h' fun p' h' => Exists.elim h' fun q' h' =>
    Exists.elim h' fun ip' h' => Exists.elim h' fun iq' h' =>
    Exists.elim h' fun hiM' h' => Exists.elim h' fun hiB' h' =>
    Exists.elim h' fun hiC' h' => Exists.elim h' fun f' h' =>
    Exists.elim h' fun g' h' => Exists.elim h' fun bB' h' =>
    Exists.elim h' fun hB' h' => Exists.elim h' fun hC' h' => ?_
  have hfEq := h.1
  have hgEq := h.2.1
  have hfb := h.2.2.1
  have hqb := h.2.2.2.1
  have hgh := h.2.2.2.2.1
  have hhB := h.2.2.2.2.2.1
  have hcellp := h.2.2.2.2.2.2.1
  have hcellq := h.2.2.2.2.2.2.2
  have hfEq' := h'.1
  have hgEq' := h'.2.1
  have hfb' := h'.2.2.1
  have hqb' := h'.2.2.2.1
  have hgh' := h'.2.2.2.2.1
  have hhB' := h'.2.2.2.2.2.1
  have hcellp' := h'.2.2.2.2.2.2.1
  have hcellq' := h'.2.2.2.2.2.2.2
  -- The slice maps of the two unpackings are isomorphic (as in `witness_iso`).
  have eM : iM ≅ iM' := isoOfIsSliceInclusion hiM hiM'
  have eB : iB ≅ iB' := isoOfIsSliceInclusion hiB hiB'
  have eC : iC ≅ iC' := isoOfIsSliceInclusion hiC hiC'
  obtain ⟨ep0⟩ := nonempty_iso_p0_of_mp mp mp'
  have e1 : iM ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft p ≅
      iM ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft p' :=
    ip ≪≫ Bicategory.whiskerRightIso ep0 iB ≪≫ Bicategory.whiskerLeftIso p₀' eB ≪≫
      ip'.symm ≪≫ Bicategory.whiskerRightIso eM.symm
        ((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft p')
  have ep : p ≅ p' := strongTransIsoOfSliceRestriction hiM e1
  have h2 : ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))) ≫ iB ≅
      ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))) ≫ iB' :=
    Bicategory.whiskerLeftIso _ eB
  have h12 := iq ≪≫ h2
  have h3 := h12 ≪≫ iq'.symm
  have h4 := h3 ≪≫ Bicategory.whiskerRightIso eC.symm
    ((Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft q')
  have eq : q ≅ q' := strongTransIsoOfSliceRestriction hiC h4
  have epM := ep
  have eqC := eq
  -- Covers along the canonical universal curve projection (descent input).
  have hcov_T := exists_flat_surjective_point_of_prestable (q := q) (iB := iB) (iC := iC)
    (hBG := hBG) (hBS := hBS) (hCG := hCG) (hCS := hCS) hiB hiC iq
  -- The two structure maps to `Spec ℂ` at the base agree, by pinned descent.
  have hhBeq : hB = (hB' : StackInGroupoids.Hom (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X (schemeStack (Spec (.of ℂ)))) := by
    show hB = hB'
    rw [hhB, hhB']
  have hbBeq : bB = (bB' : StackInGroupoids.Hom (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X (schemeStack (Spec (.of ℂ)))) := by
    apply schemeStackHom_eq_of_vcomp_eq_of_cover hcov_T
    apply hom_schemeStack_eq_of_iso
    exact eqToIso hqb ≪≫ eqToIso hhBeq ≪≫ eqToIso hqb'.symm ≪≫
      Bicategory.whiskerRightIso eqC.symm bB'
  -- Inverses of the comparison equivalences.
  haveI : ∀ a, ((f'.app a).toFunctor).IsEquivalence := fun a => hfEq' a.as.unop
  haveI : ∀ a, ((g'.app a).toFunctor).IsEquivalence := fun a => hgEq' a.as.unop
  haveI : ∀ a, ((f.app a).toFunctor).IsEquivalence := fun a => hfEq a.as.unop
  haveI : ∀ a, ((g.app a).toFunctor).IsEquivalence := fun a => hgEq a.as.unop
  let Ef' := f'.equivalenceOfIsEquivalence
  let Eg' := g'.equivalenceOfIsEquivalence
  let eleft : StackInGroupoids.Hom T'.B T.B := Ef'.inv ≫ f
  let gg : StackInGroupoids.Hom T'.C T.C := Eg'.inv ≫ g
  have hinvf : ∀ a, ((Ef'.inv.app a).toFunctor).IsEquivalence := by
    intro a
    haveI : ((Pseudofunctor.StrongTrans.id T'.B.toSchPseudofunctor).app a).toFunctor.IsEquivalence :=
      inferInstanceAs ((𝟭 (T'.B.toSchPseudofunctor.obj a)).IsEquivalence)
    haveI : (((Ef'.inv.app a).toFunctor) ⋙ ((f'.app a).toFunctor)).IsEquivalence :=
      Functor.isEquivalence_of_iso (Cat.Hom.toNatIso
        (Pseudofunctor.StrongTrans.isoApp Ef'.counit a).symm)
    exact Functor.isEquivalence_of_comp_right ((Ef'.inv.app a).toFunctor)
      ((f'.app a).toFunctor)
  have hinvg : ∀ a, ((Eg'.inv.app a).toFunctor).IsEquivalence := by
    intro a
    haveI : ((Pseudofunctor.StrongTrans.id T'.C.toSchPseudofunctor).app a).toFunctor.IsEquivalence :=
      inferInstanceAs ((𝟭 (T'.C.toSchPseudofunctor.obj a)).IsEquivalence)
    haveI : (((Eg'.inv.app a).toFunctor) ⋙ ((g'.app a).toFunctor)).IsEquivalence :=
      Functor.isEquivalence_of_iso (Cat.Hom.toNatIso
        (Pseudofunctor.StrongTrans.isoApp Eg'.counit a).symm)
    exact Functor.isEquivalence_of_comp_right ((Eg'.inv.app a).toFunctor)
      ((g'.app a).toFunctor)
  have heleftEqv : eleft.IsFiberwiseEquiv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro V
    haveI := hinvf (.mk (op V))
    haveI := hfEq V
    show (((Ef'.inv ≫ f).app (.mk (op V))).toFunctor).IsEquivalence
    have hrw : ((Ef'.inv ≫ f).app (.mk (op V))).toFunctor =
        ((Ef'.inv.app (.mk (op V))).toFunctor ⋙ (f.app (.mk (op V))).toFunctor) := rfl
    rw [hrw]
    infer_instance
  have hgEqv' : gg.IsFiberwiseEquiv := by
    rw [StackInGroupoids.Hom.isFiberwiseEquiv_iff]
    intro V
    haveI := hinvg (.mk (op V))
    haveI := hgEq V
    show (((Eg'.inv ≫ g).app (.mk (op V))).toFunctor).IsEquivalence
    have hrw : ((Eg'.inv ≫ g).app (.mk (op V))).toFunctor =
        ((Eg'.inv.app (.mk (op V))).toFunctor ⋙ (g.app (.mk (op V))).toFunctor) := rfl
    rw [hrw]
    infer_instance
  -- The base equivalence preserves structure maps.
  have hwiso : Nonempty (@Iso (T'.B.toSchPseudofunctor ⟶ (schemeStack (Spec (.of ℂ))).toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (eleft.vcomp T.theory.b) T'.theory.b) :=
    ⟨Pseudofunctor.StrongTrans.associator Ef'.inv f T.theory.b ≪≫
      Bicategory.whiskerLeftIso Ef'.inv (eqToIso hfb) ≪≫
      eqToIso (congrArg (Pseudofunctor.StrongTrans.vcomp Ef'.inv) hbBeq) ≪≫
      eqToIso (congrArg (Pseudofunctor.StrongTrans.vcomp Ef'.inv) hfb'.symm) ≪≫
      (Pseudofunctor.StrongTrans.associator Ef'.inv f' T'.theory.b).symm ≪≫
      Bicategory.whiskerRightIso Ef'.counit T'.theory.b ≪≫
      Pseudofunctor.StrongTrans.leftUnitor T'.theory.b⟩
  have hw : eleft.vcomp T.theory.b = T'.theory.b := hom_schemeStack_eq_of_iso hwiso.some
  have hw' : ∀ (T₀ : Scheme.{0}) (x : T'.B.toSchPseudofunctor.obj (.mk (op T₀))),
      T.base.str ((eleft.app (.mk (op T₀))).toFunctor.obj x) = T'.base.str x := by
    intro T₀ x
    have h := congrArg (fun (φ : T'.B.toSchPseudofunctor ⟶
        (schemeStack (Spec (.of ℂ))).toSchPseudofunctor) =>
      ((φ.app (.mk (op T₀))).toFunctor.obj x).down.as) hw
    exact h
  obtain ⟨hcT⟩ := hcellp
  obtain ⟨hcT'⟩ := hcellp'
  obtain ⟨hqcT⟩ := hcellq
  obtain ⟨hqcT'⟩ := hcellq'
  have hcellp : Nonempty (Cell((stableMapDMRealization Y n β).X, T.B;
      T'.p.vcomp eleft, T.p)) :=
    nonempty_iso_vcomp_equivInv_comp Ef'
      (Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom f') epM hcT hcT'
  have hcellq : Nonempty (Cell(T'.C, T.B; T'.q.vcomp eleft, gg.vcomp T.q)) :=
    nonempty_iso_curve_vcomp_equivInv Eg' Ef'
      (Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom g')
      (Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom f') hqcT hqcT' eqC
  have hcellh : Nonempty (Cell(T'.C, schemeStack (Spec (.of ℂ));
      gg.vcomp T.theory.h, T'.theory.h)) :=
    nonempty_iso_vcomp_equivInv_of_eq Eg'
      (Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_hom g') hgh hhBeq hgh'
  refine ⟨StackOver.Hom.mk' eleft hw', gg, ?_, ?_, ?_, ?_, ?_⟩
  · exact heleftEqv
  · exact hgEqv'
  · exact hcellp
  · exact hcellq
  · exact hcellh

end HodgeAtoms.Stack
