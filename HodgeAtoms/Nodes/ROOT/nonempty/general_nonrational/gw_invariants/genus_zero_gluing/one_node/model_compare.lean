module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.curve_model
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import HodgeAtoms.Nodes.«def».stack_layer.product_over_scheme.maps
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer

/-! # Two stacks of prestable curves with their universal curves are equivalent -/

public section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
open MarkedCurveSections
set_option backward.isDefEq.respectTransparency false

local notation "fib[" f "," T "]" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f T)
local notation "pf(" X ")" => StackInGroupoids.toSchPseudofunctor X

/-- A map between two products of the same stack and the same scheme that is compatible with the
projections is an equivalence over every scheme. -/
theorem isEquivalence_app_of_product {X X' M S : SchPseudofunctor.{0}} (b : X ⟶ M) (s : X ⟶ S)
    (b' : X' ⟶ M) (s' : X' ⟶ S) (T : LocallyDiscrete Scheme.{0}ᵒᵖ)
    (h : (fib[b,T].prod' fib[s,T]).IsEquivalence) (h' : (fib[b',T].prod' fib[s',T]).IsEquivalence)
    (a : X ⟶ X') (eb : a ≫ b' ≅ b) (es : a ≫ s' ≅ s) : fib[a,T].IsEquivalence := by
  have e : fib[a,T] ⋙ fib[b',T].prod' fib[s',T] ≅ fib[b,T].prod' fib[s,T] :=
    NatIso.ofComponents (fun x => Iso.prod
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eb T)).app x)
      ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp es T)).app x))
      (fun f => Prod.ext ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp eb T)).hom.naturality f)
        ((Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp es T)).hom.naturality f))
  have : (fib[a,T] ⋙ fib[b',T].prod' fib[s',T]).IsEquivalence := Functor.isEquivalence_of_iso e.symm
  exact Functor.isEquivalence_of_comp_right _ (fib[b',T].prod' fib[s',T])

/-- **Two models of the stack of prestable curves and its universal curve are equivalent.** The
equivalences of the bases and of the curves form a Cartesian square and are compatible with the
marked curves and with the maps to `Spec ℂ`. -/
theorem CurveStackModel.exists_equiv {n : ℕ} {B C B' C' : StackInGroupoids.{0}}
    {q : StackInGroupoids.Hom C B} {s : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ)))}
    {q' : StackInGroupoids.Hom C' B'} {s' : StackInGroupoids.Hom B' (schemeStack (Spec (.of ℂ)))}
    (m : CurveStackModel n q s) (m' : CurveStackModel n q' s') :
    ∃ (a : pf(B) ⟶ pf(B')) (t : pf(C) ⟶ pf(C')),
      StackInGroupoids.Hom.IsFiberwiseEquiv (X := B) (Y := B') a ∧
      StackInGroupoids.Hom.IsFiberwiseEquiv (X := C) (Y := C') t ∧
      IsTwoCartesian (A := C) (B := C') (C := B) (D := B') t q q' a ∧
      Nonempty (a ≫ m'.b ≅ m.b) ∧
      Nonempty (a ≫ (show pf(B') ⟶ pf(schemeStack (Spec (.of ℂ))) from s') ≅ s) ∧
      Nonempty (t ≫ (show pf(C') ⟶ pf(B') from q') ≅ (show pf(C) ⟶ pf(B) from q) ≫ a) := by
  let h := schemeStack (Spec (.of ℂ))
  let σ : pf(B) ⟶ pf(h) := s
  let σ' : pf(B') ⟶ pf(h) := s'
  let κ : pf(C) ⟶ pf(B) := q
  let κ' : pf(C') ⟶ pf(B') := q'
  obtain ⟨a, ⟨ab⟩, ⟨as⟩⟩ := exists_hom_of_product_over_scheme m'.b σ' m'.base_equiv m.b σ
  obtain ⟨t, ⟨tc⟩, ⟨ts⟩⟩ := exists_hom_of_product_over_scheme m'.c (κ' ≫ σ') m'.curve_equiv m.c (κ ≫ σ)
  let c : κ ≫ m.b ≅ m.c ≫ projection.{0} n := m.comm
  let c' : κ' ≫ m'.b ≅ m'.c ≫ projection.{0} n := m'.comm
  obtain ⟨e, -⟩ := exists_iso_of_product_over_scheme m'.b σ' m'.base_equiv (t ≫ κ') (κ ≫ a)
    (α_ t κ' m'.b ≪≫ Bicategory.whiskerLeftIso t c' ≪≫ (α_ t m'.c _).symm ≪≫
      Bicategory.whiskerRightIso tc _ ≪≫ c.symm ≪≫ Bicategory.whiskerLeftIso κ ab.symm ≪≫
      (α_ κ a m'.b).symm)
    ⟨α_ t κ' σ' ≪≫ ts ≪≫ Bicategory.whiskerLeftIso κ as.symm ≪≫ (α_ κ a σ').symm⟩
  have ha : StackInGroupoids.Hom.IsFiberwiseEquiv (X := B) (Y := B') a := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun T =>
    isEquivalence_app_of_product m.b σ m'.b σ' ⟨op T⟩ (m.base_equiv _) (m'.base_equiv _) a ab as
  have ht : StackInGroupoids.Hom.IsFiberwiseEquiv (X := C) (Y := C') t := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun T =>
    isEquivalence_app_of_product m.c (κ ≫ σ) m'.c (κ' ≫ σ') ⟨op T⟩ (m.curve_equiv _) (m'.curve_equiv _) t
      tc ts
  refine ⟨a, t, ha, ht, ?_, ⟨ab⟩, ⟨as⟩, ⟨e⟩⟩
  refine isTwoCartesian_of_isFiberwiseEquiv ht ha e.hom.as fun U => ?_
  rw [← Pseudofunctor.StrongTrans.isoApp_hom]
  infer_instance

end HodgeAtoms.Stack
