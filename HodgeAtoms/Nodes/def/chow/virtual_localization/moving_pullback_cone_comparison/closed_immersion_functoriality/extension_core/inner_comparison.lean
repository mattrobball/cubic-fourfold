module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.overlap_data.api
public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.field_values
import StacksFrontier.AlgebraicGeometry.Spaces.Thickenings.ChartNerveClosed
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.inner_naturality
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.inner_quotient
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.inner_span
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.chart_morphism.pair_base.api
import StacksFrontier.AlgebraicGeometry.Pushout.ClosedImmersionIntegral
public section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces MonoidalCategory
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)
open HomologicalComplex

namespace HodgeAtoms.Stack

set_option quotPrecheck false in
local notation "Mod(" X ")" => SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X))

attribute [local instance] smallEtaleHasDerivedCategory etaleSite_hasPullbacks

open CategoryTheory.Pseudofunctor.CoGrothendieck (map)
open scoped Classical AlgebraicGeometry
open CategoryTheory.Bicategory
open scoped Bicategory
set_option backward.isDefEq.respectTransparency false in
/-- The inner conormal surjection supplies the second transition frame on the common centre. -/
theorem coneSpecialization_innerComparison {X F S : StackInGroupoids.{0}}
    {p : X.toSchPseudofunctor ⟶ S.toSchPseudofunctor} (f : StackInGroupoids.Hom F X)
    (N : StackFiniteLocallyFreeModule F) (ν : StackConormalSurjection f N)
    {W₁ W₂ W : RelativeConeEmbeddingChart p} [IsAffine W.P] [IsAffine W.U]
    [IsAffine W₁.P] [IsAffine W₂.P] [IsAffine W₁.U] [IsAffine W₂.U]
    (s₁ : EmbeddingChartMorphism (g := 𝟙 X.toSchPseudofunctor) (i := 𝟙 S.toSchPseudofunctor)
      (Bicategory.leftUnitor p ≪≫ (Bicategory.rightUnitor p).symm) W₁ W)
    (s₂ : EmbeddingChartMorphism (g := 𝟙 X.toSchPseudofunctor) (i := 𝟙 S.toSchPseudofunctor)
      (Bicategory.leftUnitor p ≪≫ (Bicategory.rightUnitor p).symm) W₂ W)
    [Etale s₁.h] [Etale s₂.h]
    {z z₁ z₂ : F.toSchPseudofunctor.CoGrothendieck} [IsAffine z.base] [IsAffine z₁.base] [IsAffine z₂.base]
    (a : (map f).obj z ⟶ W.point) (a₁ : (map f).obj z₁ ⟶ W₁.point) (a₂ : (map f).obj z₂ ⟶ W₂.point)
    (l₁ : z ⟶ z₁) (l₂ : z ⟶ z₂)
    (h₁ : a ≫ s₁.pointMap = (map f).map l₁ ≫ a₁) (h₂ : a ≫ s₂.pointMap = (map f).map l₂ ≫ a₂)
    {K' : Type} [Field K'] (v : F.toSchPseudofunctor.obj ⟨op (Spec (.of K'))⟩)
    (n : (⟨Spec (.of K'), v⟩ : F.toSchPseudofunctor.CoGrothendieck) ⟶ z)
    {R₁ R₂ : CommRingCat.{0}} (x₁ : Spec (.of K') ⟶ Spec R₁) (x₂ : Spec (.of K') ⟶ Spec R₂)
    [ca : AlgebraicGeometry.IsClosedImmersion a.base] [ca₁ : AlgebraicGeometry.IsClosedImmersion a₁.base]
    [ca₂ : AlgebraicGeometry.IsClosedImmersion a₂.base]
    (ht : Nonempty (IsTerminal (CostructuredArrow.mk a)))
    (ht₁ : Nonempty (IsTerminal (CostructuredArrow.mk a₁))) (ht₂ : Nonempty (IsTerminal (CostructuredArrow.mk a₂))) :
  let I := RingHom.ker W.i.appTop.hom
  let J := RingHom.ker (a.base ≫ W.i).appTop.hom
  let y := (Scheme.ΓSpecIso (.of K')).hom.hom.comp (n.base ≫ a.base ≫ W.i).appTop.hom
  let o : F.toSchPseudofunctor.CoGrothendieck := ⟨Spec (.of K'), v⟩
  let Q := stackFiniteLocallyFree_pullback (𝟙 F.toSchPseudofunctor) N
  let good := fun (T : RelativeConeEmbeddingChart p) (z : F.toSchPseudofunctor.CoGrothendieck)
      (a : (map f).obj z ⟶ T.point) (hc : AlgebraicGeometry.IsClosedImmersion a.base)
      (ht : Nonempty (IsTerminal (CostructuredArrow.mk a))) {m : ℕ}
      (b : Module.Basis (Fin m) Γ(z.base, ⊤) (Q.carrier.val.obj (op z))) (α : Fin m → Γ(T.P, ⊤)) =>
    let C : ClosedBaseChangeChart f := ⟨T.U,T.toSource,z,a,hc,ht⟩
    let j : z.base ⟶ T.U := a.base
    ∃ (sm : IsRepresentableWith (HoldsViaSome @Smooth) C.t) (d : Fin m → Γ(j.ker.sheaf, ⊤))
      (θ : Fin m → Γ((N.pullback z).dual.obj, ⊤)),
      (∀ i, j.ker.sheafι.app ⊤ (d i) = T.i.appTop (α i)) ∧
      (∀ i, (ν.map C sm).app ⊤ (θ i) = -(Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤
        (j.pullbackSections j.ker.sheaf ⊤ (d i)))) ∧
      (∀ i h,
        let t := ((Scheme.Modules.pullbackId z.base).hom.app (N.pullback z).obj).app ⊤
            ((N.pullbackIso z).hom.app (op (Over.mk (𝟙 z))) (b h))
        (verticalEvaluation (N.pullback z) t).app ⊤ (θ i) =
                if i = h then (1 : Γ(z.base, ⊤)) else 0)
  ∀ {n₁ n₂ : ℕ} (α₁ : Fin n₁ → Γ(W₁.P, ⊤)) (α₂ : Fin n₂ → Γ(W₂.P, ⊤))
    (r₁ : Fin n₁ → R₁) (r₂ : Fin n₂ → R₂)
    (b₁ : Module.Basis (Fin n₁) Γ(z₁.base, ⊤) (Q.carrier.val.obj (op z₁)))
    (b₂ : Module.Basis (Fin n₂) Γ(z₂.base, ⊤) (Q.carrier.val.obj (op z₂))),
    good W₁ z₁ a₁ ca₁ ht₁ b₁ α₁ → good W₂ z₂ a₂ ca₂ ht₂ b₂ α₂ →
    (∑ i, x₁.appTop ((Scheme.ΓSpecIso _).inv (r₁ i)) •
      (show Q.carrier.val.obj (op o) from Q.carrier.val.map (n ≫ l₁).op (b₁ i))) =
    (∑ i, x₂.appTop ((Scheme.ΓSpecIso _).inv (r₂ i)) •
      (show Q.carrier.val.obj (op o) from Q.carrier.val.map (n ≫ l₂).op (b₂ i))) →
    ∃ (D : Type 1) (_ : AddCommGroup D) (_ : Module Γ(W.P, ⊤) D)
      (l : D →ₛₗ[Ideal.Quotient.mk (I ⊔ J ^ 2)] (Γ(W.P, ⊤) ⧸ (I ⊔ J ^ 2))) (w : D →ₛₗ[y] K')
      (e₁ : Fin n₁ → D) (e₂ : Fin n₂ → D),
      Submodule.span Γ(W.P, ⊤) (Set.range e₁) = ⊤ ∧
      (∀ i, l (e₁ i) = Ideal.Quotient.mk _ (s₁.r.appTop (α₁ i))) ∧
      (∀ i, w (e₁ i) = (Spec.preimage x₁).hom (r₁ i)) ∧
      (∀ i, l (e₂ i) = Ideal.Quotient.mk _ (s₂.r.appTop (α₂ i))) ∧
      (∀ i, w (e₂ i) = (Spec.preimage x₂).hom (r₂ i)) := by
  intro I J y o Q good n₁ n₂ α₁ α₂ r₁ r₂ b₁ b₂ hb₁ hb₂ hv
  obtain ⟨sm₁, d₁, θ₁, hd₁, hν₁, hθ₁⟩ := hb₁
  obtain ⟨sm₂, d₂, θ₂, hd₂, hν₂, hθ₂⟩ := hb₂
  let C : ClosedBaseChangeChart f := ⟨W.U,W.toSource,z,a,ca,ht⟩
  let A₁ : ClosedBaseChangeChart f := ⟨W₁.U,W₁.toSource,z₁,a₁,ca₁,ht₁⟩
  let A₂ : ClosedBaseChangeChart f := ⟨W₂.U,W₂.toSource,z₂,a₂,ca₂,ht₂⟩
  have sc : IsRepresentableWith (HoldsViaSome @Smooth) C.t :=
    isRepresentableWith_smooth_of_etale W.etale
  let _ := W.isClosedImmersion
  let ρ := (a.base ≫ W.i).appTop.hom
  have sur : Function.Surjective ρ := Stacks.Pushout.surjective_appTop_of_isClosedImmersion _
  let M := Γ((N.pullback z).dual.obj, ⊤)
  let D := ULift.{1} M
  let : Module Γ(W.P, ⊤) D := Module.compHom D ρ
  let down : D →ₛₗ[ρ] M :=
    { toFun := ULift.down
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let e₁ : Fin n₁ → D := fun j => ULift.up
    ((dualPullbackIsoOfIso l₁.base _ _ (stackFiniteLocallyFree_trans N l₁)).hom.app ⊤
        (l₁.base.pullbackSections (N.pullback z₁).dual.obj ⊤ (θ₁ j)))
  let e₂ : Fin n₂ → D := fun j => ULift.up
    ((dualPullbackIsoOfIso l₂.base _ _ (stackFiniteLocallyFree_trans N l₂)).hom.app ⊤
        (l₂.base.pullbackSections (N.pullback z₂).dual.obj ⊤ (θ₂ j)))
  have span : Submodule.span Γ(W.P, ⊤) (Set.range e₁) = ⊤ := by
    let U := Submodule.span Γ(W.P, ⊤) (Set.range e₁)
    let V : Submodule Γ(z.base, ⊤) M :=
      { carrier := {x | (ULift.up x : D) ∈ U}
        add_mem' := fun hx hy => U.add_mem hx hy
        zero_mem' := U.zero_mem
        smul_mem' := by
          intro r x hx
          obtain ⟨r, rfl⟩ := sur r
          exact U.smul_mem r hx }
    have hV : ⊤ ≤ V := by
      rw [← coneSpecialization_innerSpan N l₁ b₁ θ₁ hθ₁]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨j,rfl⟩
      exact Submodule.subset_span (Set.mem_range_self (f := e₁) j)
    exact top_unique fun x _ => hV (show x.down ∈ ⊤ from Submodule.mem_top)
  obtain ⟨q,hq⟩ := coneSpecialization_innerQuotient (Z := z.base) (U := W.U) a.base W.i
  let : Module Γ(W.P, ⊤) Γ(a.base.conormal.obj, ⊤) := Module.compHom _ ρ
  let l : D →ₛₗ[Ideal.Quotient.mk (I ⊔ J ^ 2)] (Γ(W.P, ⊤) ⧸ (I ⊔ J ^ 2)) :=
    { toFun := fun x => q (-((ν.map C sc).app ⊤ (down x)))
      map_add' := by
        intro x y
        rw [map_add, map_add, neg_add, map_add]
      map_smul' := by
        intro r x
        rw [map_smulₛₗ, Scheme.Modules.Hom.app_smul, ← smul_neg]
        exact q.map_smulₛₗ r _ }
  let v₀ : N.carrier.val.obj (op o) := ∑ j, x₁.appTop ((Scheme.ΓSpecIso _).inv (r₁ j)) •
      (show N.carrier.val.obj (op o) from N.carrier.val.map (n ≫ l₁).op (b₁ j))
  have hy : ∀ t, (Scheme.ΓSpecIso (.of K')).hom (n.base.appTop (ρ t)) = y t := by
    intro t
    dsimp only [y, RingHom.comp_apply]
    rw [Scheme.Hom.comp_appTop]
    rfl
  have hm {t : F.toSchPseudofunctor.CoGrothendieck} (k : o ⟶ t) (x : Q.carrier.val.obj (op t)) :
      Q.carrier.val.map k.op x = N.carrier.val.map k.op x := by
    change N.carrier.val.map ((map (𝟙 F.toSchPseudofunctor)).map k).op x = _
    rw [Pseudofunctor.CoGrothendieck.map_id_map]
    rfl
  obtain ⟨w, hw⟩ := coneSpecialization_fieldValues N v n v₀ ρ y hy down
  refine ⟨D, inferInstance, inferInstance, l, w, e₁, e₂, span, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨d, hd, hν⟩ := coneSpecialization_innerNaturality ν C A₁ sc sm₁ l₁ s₁.pointMap h₁
      (θ₁ i) (d₁ i) (hν₁ i)
    change q (-((ν.map C sc).app ⊤ ((dualPullbackIsoOfIso l₁.base _ _
      (stackFiniteLocallyFree_trans N l₁)).hom.app ⊤
      (l₁.base.pullbackSections (N.pullback z₁).dual.obj ⊤ (θ₁ i))))) = _
    erw [hν, neg_neg]
    apply hq
    refine hd.trans ?_
    erw [hd₁, s₁.pointMap_base]
    exact DFunLike.congr_fun (congrArg (fun m => m.appTop.hom) s₁.comm.symm) (α₁ i)
  · intro i
    exact hw l₁ b₁ x₁ r₁ rfl i (θ₁ i) (e₁ i) (by
      intro j
      dsimp only
      rw [hθ₁]
      split <;> simp_all only) rfl
  · intro i
    obtain ⟨d, hd, hν⟩ := coneSpecialization_innerNaturality ν C A₂ sc sm₂ l₂ s₂.pointMap h₂
      (θ₂ i) (d₂ i) (hν₂ i)
    change q (-((ν.map C sc).app ⊤ ((dualPullbackIsoOfIso l₂.base _ _
      (stackFiniteLocallyFree_trans N l₂)).hom.app ⊤
      (l₂.base.pullbackSections (N.pullback z₂).dual.obj ⊤ (θ₂ i))))) = _
    erw [hν, neg_neg]
    apply hq
    refine hd.trans ?_
    erw [hd₂, s₂.pointMap_base]
    exact DFunLike.congr_fun (congrArg (fun m => m.appTop.hom) s₂.comm.symm) (α₂ i)
  · intro i
    refine hw l₂ b₂ x₂ r₂ ?_ i (θ₂ i) (e₂ i) (by
      intro j
      dsimp only
      rw [hθ₂]
      split <;> simp_all only) rfl
    refine Eq.trans ?_ (hv.trans ?_)
    · apply Finset.sum_congr rfl
      intro j _
      exact congrArg (fun v : N.carrier.val.obj (op o) =>
        x₁.appTop ((Scheme.ΓSpecIso _).inv (r₁ j)) • v) (hm (n ≫ l₁) (b₁ j)).symm
    · apply Finset.sum_congr rfl
      intro j _
      exact congrArg (fun v : N.carrier.val.obj (op o) =>
        x₂.appTop ((Scheme.ΓSpecIso _).inv (r₂ j)) • v) (hm (n ≫ l₂) (b₂ j))


end HodgeAtoms.Stack
