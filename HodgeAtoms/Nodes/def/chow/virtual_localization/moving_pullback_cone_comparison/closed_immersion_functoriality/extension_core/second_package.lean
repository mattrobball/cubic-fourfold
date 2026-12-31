module
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.second_inputs
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.second_projection
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.second_arrow_identity
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.vertical_chart
import HodgeAtoms.Nodes.def.stack_layer.users.dm_stacks.composition_representable_smooth
public noncomputable section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck (map map_comp_eq)
open scoped Bicategory Pseudofunctor.StrongTrans Classical
namespace HodgeAtoms.Stack
set_option quotPrecheck false in
local notation "S(" Q "," x "," b ")" =>
  ((Scheme.Modules.pullbackId (x).base).hom.app ((Q).pullback x).obj).app ⊤
    (((Q).pullbackIso x).hom.app (op (Over.mk (𝟙 x))) b)
set_option quotPrecheck false in
local notation "K(" j "," s ")" =>
  Scheme.Modules.Hom.app (j).conormalObjIsoPullbackKer.inv ⊤
    (Scheme.Hom.pullbackSections j (j).ker.sheaf ⊤ s)

set_option backward.isDefEq.respectTransparency false in
theorem coneSpecialization_secondPackage {G W : StackInGroupoids.{0}}
    {hW : IsDeligneMumford W} {d e : ℕ} {A U Q : StackFiniteLocallyFreeModule W}
    (V : AlgebraicVectorBundleTotalSpaceZeroSection W hW d A)
    (D : AlgebraicVectorBundleTotalSpaceZeroSection W hW e Q)
    (ξ : StackConormalSurjection D.zero Q) (hξ : BundleVerticalConormal D ξ)
    (j : U.carrier ⟶ A.carrier) (p : A.carrier ⟶ Q.carrier) (hj : j ≫ p = 0)
    (g : StackInGroupoids.Hom G W) (i : StackInGroupoids.Hom G V.total)
    (b : StackInGroupoids.Hom V.total D.total)
    (hi : IsClosedImmersion i) (cart : IsTwoCartesian g i D.zero b)
    (hip : i.vcomp V.proj = g) (hbp : b.vcomp D.proj = V.proj)
    (hb : IsRepresentableWith (HoldsViaSome @Smooth) b)
    (h : (g.vcomp D.zero).vcomp D.proj = (i.vcomp b).vcomp D.proj)
    (cell : @Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := G.toSchPseudofunctor) (G := D.total.toSchPseudofunctor))
          (g.vcomp D.zero) (i.vcomp b))
    (hc : ∀ (T : Scheme) (y : G.toSchPseudofunctor.obj ⟨op T⟩),
        (D.proj.app ⟨op T⟩).toFunctor.map (cellAt cell.hom ⟨op T⟩ y) =
          cellAt (@eqToIso _ (Pseudofunctor.StrongTrans.homCategory
            (F := G.toSchPseudofunctor) (G := W.toSchPseudofunctor)) _ _ h).hom ⟨op T⟩ y)
    {S T : Scheme.{0}} (t : StackInGroupoids.Hom (schemeStack S) G)
    (τ : StackInGroupoids.Hom (schemeStack T) V.total)
    (hτ : IsRepresentableWith (HoldsViaSome @Smooth) τ)
    (l : (map i).obj (schemePointObject t) ⟶ schemePointObject τ)
    (term : Nonempty (IsTerminal (CostructuredArrow.mk l)))
    [cl : AlgebraicGeometry.IsClosedImmersion (show S ⟶ T from l.base)]
    {u : W.toSchPseudofunctor.CoGrothendieck}
    (k : (map V.proj).obj (schemePointObject τ) ⟶ u)
    (n : (map g).obj (schemePointObject t) ⟶ u)
    (hl : (map V.proj).map l ≫ k = eqToHom (Functor.congr_obj (congrArg map hip) (schemePointObject t)) ≫ n)
    {I J : Type} [Fintype I] [Fintype J]
    (a : I ⊕ J → A.carrier.val.obj (op u)) (v : I → Q.carrier.val.obj (op u))
    (r : I ⊕ J → Γ(T, ⊤)) :
    let x := schemePointObject t
    let y := schemePointObject τ
    let z := (map V.proj).obj y
    let m : S ⟶ T := l.base
    let L := stackFiniteLocallyFree_pullback g Q
    let v' : I → L.carrier.val.obj (op x) := fun o => Q.carrier.val.map n.op (v o)
    ∀ (_ : HEq (D.universal.1 (op ((map b).obj y)))
          (p.val.app (op z) (V.universal.1 (op y))))
      (_ : V.universal.1 (op y) =
        -(∑ o, r o • (show A.carrier.val.obj (op z) from A.carrier.val.map k.op (a o))))
      (_ : ∀ o, p.val.app (op z) (A.carrier.val.map k.op (a (.inl o))) =
        Q.carrier.val.map k.op (v o))
      (_ : ∀ o, ∃ t, A.carrier.val.map k.op (a (.inr o)) = j.val.app (op z) t)
      (_ : ∀ o, ∃ θ : Γ((Q.pullback u).dual.obj, ⊤), ∀ d,
        (verticalEvaluation (Q.pullback u) S(Q,u,v d)).app ⊤ θ =
          if o = d then (1 : Γ(u.base, ⊤)) else 0)
      (_ : ∀ o : I, ∃ s : Γ(m.ker.sheaf, ⊤), m.ker.sheafι.app ⊤ s = r (.inl o)),
      ∃ (C : ClosedBaseChangeChart D.zero) (hC : IsRepresentableWith (HoldsViaSome @Smooth) C.t)
        (α : (map g).obj x ⟶ C.u) (β : (map b).obj y ⟶ schemePointObject C.t)
        (_ : (map D.zero).map α ≫ C.arrow =
          squareCellComponent g D.zero i b cell x ≫ (map b).map l ≫ β)
        (sq : IsPullback m (show S ⟶ C.u.base from α.base)
          (show T ⟶ C.T from β.base) C.immersion),
        let E := L.pullback x
        let ψ : E.dual.obj ⟶ m.conormal.obj :=
          (dualPullbackIsoOfIso α.base _ _ (stackFiniteLocallyFree_trans Q α)).inv ≫
            (Scheme.Modules.pullback α.base).map (ξ.map C hC) ≫
            @conormalCartesianMap _ _ _ _ _ _ _ _ C.closed cl sq
        ∀ o : I, ∃ (θ : Γ(E.dual.obj, ⊤)) (s : Γ(m.ker.sheaf, ⊤)),
          (∀ d, (verticalEvaluation E S(L,x,v' d)).app ⊤ θ =
            if o = d then (1 : Γ(S, ⊤)) else 0) ∧
          m.ker.sheafι.app ⊤ s = r (.inl o) ∧ ψ.app ⊤ θ = -K(m,s) := by
  intro x y z m L v' hβ ev left right hd hs
  obtain ⟨hbase,hclosed,hterm⟩ := coneSpecialization_verticalChart cell cart hi t τ l term
  let C : ClosedBaseChangeChart D.zero := ⟨T, τ.vcomp b, (map g).obj x,
    squareCellComponent g D.zero i b cell x ≫ (map b).map l, hclosed, hterm⟩
  have hC : IsRepresentableWith (HoldsViaSome @Smooth) C.t := compositionRepresentableSmooth τ b hτ hb
  have sq : IsPullback m (𝟙 S) (𝟙 T) C.immersion := by
    rw [show C.immersion = m from hbase]
    exact IsPullback.of_id_snd
  refine ⟨C,hC,𝟙 _,𝟙 _,?_,sq,?_⟩
  · rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
  let e := (map_comp_eq b D.proj).symm.trans (congrArg map hbp)
  let f := eqToHom (Functor.congr_obj e y) ≫ k
  have hf : verticalChartArrow D C ≫ f = n :=
    coneSpecialization_secondArrowIdentity D g V.proj i b hip hbp h cell hc x τ l k n hl hclosed hterm
  have he := coneSpecialization_secondProjection V D j p hj b y hβ (Functor.congr_obj e y)
    k a v r ev left right
  choose s hsec using hs
  have hr (o : I) : m.ker.sheafι.app ⊤ (s o) = Scheme.Hom.appTop (𝟙 T) (r (.inl o)) := by
    rw [hsec]
    rfl
  have hv (o : I) : v' o = Q.carrier.val.map (𝟙 ((map g).obj x)).op
      (Q.carrier.val.map (verticalChartArrow D C ≫ f).op (v o)) := by
    rw [hf]
    simp
    rfl
  intro E ψ o
  obtain ⟨θ,hθ,hψ⟩ := coneSpecialization_secondInputs D ξ hξ g C hC x m
    (𝟙 _) (𝟙 _) sq f v (fun i => r (.inl i)) he hd s hr v' hv o
  exact ⟨θ,s o,hθ,hsec o,hψ⟩
end HodgeAtoms.Stack
