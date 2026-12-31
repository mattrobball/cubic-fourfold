module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.prefix_fixing
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.mixed_reduction.point_cell
public section
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option quotPrecheck false
local notation "St" => StackInGroupoids.toSchPseudofunctor
local notation "H₂(" Y ")" =>
  AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint (SmoothProjectiveComplexVariety.over Y))
local notation "M(" Y "," n "," β ")" => stableMapDMRealization Y n β
local notation "ap(" f "," S ")" => Cat.Hom.toFunctor (Pseudofunctor.StrongTrans.app f ⟨op S⟩)
local notation "ob(" A "," S ")" => (StackInGroupoids.toSchPseudofunctor A).obj ⟨op S⟩
local notation "pt(" e "," S "," x ")" => ((e).hom.as.app ⟨op S⟩).toNatTrans.app x
local notation "F(" f "," V ")" => ((f).app V).toFunctor

/-- Given the values of a translated stable map on the identified
domain, a fixing isomorphism inducing the indicated loop exists precisely
when the inverse loop has the specified effect on the map. -/
theorem bigJFixed_prefix_bridge {Y : SmoothProjectiveComplexVariety} {β : H₂(Y)} {n : ℕ}
    {T : PrestableTheory Y n β} (m : T.CurveModel) {Q P B : StackInGroupoids.{0}}
    {pr act : St P ⟶ St M(Y,n,β).X} (u : pr ≫ T.p ≅ act ≫ T.p)
    {τ : St Q ⟶ St M(Y,n,β).X} {j : St Q ⟶ St P} (ep : j ≫ pr ≅ τ)
    {d : St Q ⟶ St B} (γ : St B ⟶ St T.B) (c : τ ≫ T.p ≅ d ≫ γ)
    (η : d ≅ d) (value : ∀ (S : Scheme.{0}) (x : ob(Q,S)),
      (m.family ((ap(γ,S)).obj ((ap(d,S)).obj x))).space.left.obj ⟶ yoneda.obj Y.scheme)
    (trans : ∀ (S : Scheme.{0}) (x : ob(Q,S)),
      m.domainValue ((ap(j ≫ act,S)).obj x)
        (cellAt u.inv ⟨op S⟩ ((ap(j,S)).obj x) ≫
          (ap(T.p,S)).map (pt(ep,S,x)) ≫ pt(c,S,x)) =
        value S x) :
    (∃ ea : j ≫ act ≅ τ, ∀ V x,
      F(T.p,V).map (cellAt ep.hom V x) ≫ cellAt c.hom V x ≫ F(γ,V).map (cellAt η.hom V x) =
        cellAt u.hom V (F(j,V).obj x) ≫ F(T.p,V).map (cellAt ea.hom V x) ≫ cellAt c.hom V x) ↔
    ∀ (S : Scheme.{0}) (x : ob(Q,S)), m.domainValue ((ap(τ,S)).obj x)
      (pt(c,S,x) ≫ (ap(γ,S)).map (cellAt η.inv ⟨op S⟩ x)) =
        value S x := by
  let w := (α_ j act T.p) ≪≫ whiskerLeftIso j u.symm ≪≫ (α_ j pr T.p).symm ≪≫
    whiskerRightIso ep T.p ≪≫ c
  let v := c ≪≫ whiskerRightIso η.symm γ
  have hw (S : Scheme.{0}) (x : ob(Q,S)) : pt(w,S,x) =
      cellAt u.inv ⟨op S⟩ ((ap(j,S)).obj x) ≫
          (ap(T.p,S)).map (pt(ep,S,x)) ≫ pt(c,S,x) := by
    change 𝟙 _ ≫ _ ≫ 𝟙 _ ≫ _ ≫ _ = _
    rw [Category.id_comp, Category.id_comp]
    rfl
  have lift := bigJFixed_prefix_fixing m (j ≫ act) τ w v
  have he (ea : j ≫ act ≅ τ) (V : LocallyDiscrete Scheme.{0}ᵒᵖ) (x : (St Q).obj V) :
      F(T.p,V).map (cellAt ep.hom V x) ≫ cellAt c.hom V x ≫ F(γ,V).map (cellAt η.hom V x) =
        cellAt u.hom V (F(j,V).obj x) ≫ F(T.p,V).map (cellAt ea.hom V x) ≫ cellAt c.hom V x ↔
      cellAt (whiskerRightIso ea T.p ≪≫ v).hom V x = cellAt w.hom V x := by
    rcases V with ⟨S⟩
    change _ ↔ (ap(T.p,S.unop)).map (pt(ea,S.unop,x)) ≫ pt(c,S.unop,x) ≫
        (ap(γ,S.unop)).map (cellAt η.inv ⟨S⟩ x) = pt(w,S.unop,x)
    rw [hw]
    have move {C : Type 1} [Category.{0} C] {a b c d : C} (i : a ⟶ b) (ii : b ⟶ a)
        (k : d ⟶ d) (ki : d ⟶ d) (hi : i ≫ ii = 𝟙 _) (hk : ki ≫ k = 𝟙 _)
        (hi₂ : ii ≫ i = 𝟙 _) (hk₂ : k ≫ ki = 𝟙 _) (f : a ⟶ c) (g : b ⟶ c) (l : c ⟶ d) :
        f ≫ l ≫ k = i ≫ g ≫ l ↔ g ≫ l ≫ ki = ii ≫ f ≫ l := by
      let _ : IsIso i := ⟨ii, hi, hi₂⟩
      let _ : IsIso k := ⟨ki, hk₂, hk⟩
      nth_rw 1 [eq_comm]
      conv_rhs => rw [← cancel_epi i, ← cancel_mono k]
      simp only [Category.assoc, hk, Category.comp_id, ← Category.assoc i ii, hi, Category.id_comp]
    refine move (C := ob(T.B,S.unop)) _ _ _ _ ?_ ?_ ?_ ?_ _ _ _
    · exact congrArg (fun k => cellAt k ⟨S⟩ ((ap(j,S.unop)).obj x)) u.hom_inv_id
    · erw [← Functor.map_comp, ← (ap(γ,S.unop)).map_id ((ap(d,S.unop)).obj x)]
      exact congrArg (fun k => (ap(γ,S.unop)).map (cellAt k ⟨S⟩ x)) η.inv_hom_id
    · exact congrArg (fun k => cellAt k ⟨S⟩ ((ap(j,S.unop)).obj x)) u.inv_hom_id
    · erw [← Functor.map_comp, ← (ap(γ,S.unop)).map_id ((ap(d,S.unop)).obj x)]
      exact congrArg (fun k => (ap(γ,S.unop)).map (cellAt k ⟨S⟩ x)) η.hom_inv_id
  constructor
  · rintro ⟨ea,h⟩ S x
    have l := lift.mpr ⟨ea,by
      apply Iso.ext
      ext V y
      exact (he ea V y).mp (h V y)⟩ S x
    erw [hw, trans S x] at l
    exact l.symm
  · intro h
    obtain ⟨ea,ha⟩ := lift.mp (by
      intro S x
      erw [hw, trans S x]
      exact (h S x).symm)
    exact ⟨ea,fun V x => (he ea V x).mpr (congrArg (fun k => cellAt k.hom V x) ha)⟩
end HodgeAtoms.Stack
