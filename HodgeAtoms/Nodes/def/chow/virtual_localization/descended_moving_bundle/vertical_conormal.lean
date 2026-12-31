module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.chow.virtual_localization.stack_conormal_surjection
public import HodgeAtoms.Nodes.def.algebraic_vector_bundle_total_space_zero_section
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
public import HodgeAtoms.Nodes.def.chow.virtual_localization.descended_moving_bundle.conormal_class_detects
import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.scheme_vanishing_representation
import HodgeAtoms.Nodes.def.chow.virtual_localization.stack_conormal_surjection.composition
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_cartesian_map.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.descended_moving_bundle.conormal_cover_descent
import HodgeAtoms.Nodes.def.vector_bundle_projective_completion_chart_package.stack_carrier_projection_naturality
public import HodgeAtoms.Nodes.def.chow.virtual_localization.descended_moving_bundle.vertical_value
public import HodgeAtoms.Nodes.def.chow.virtual_localization.descended_moving_bundle.vertical_change
public import HodgeAtoms.Nodes.def.chow.virtual_localization.descended_moving_bundle.vertical_zero
public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open Pseudofunctor.CoGrothendieck (map)
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u
variable {W : StackInGroupoids.{u}} {hW : IsDeligneMumford W}
    {r : ℕ} {Q : StackFiniteLocallyFreeModule W}
    (D : AlgebraicVectorBundleTotalSpaceZeroSection W hW r Q)

def BundleVerticalConormal {W : StackInGroupoids.{u}} {hW : IsDeligneMumford W}
    {r : ℕ} {Q : StackFiniteLocallyFreeModule W}
    (D : AlgebraicVectorBundleTotalSpaceZeroSection W hW r Q)
    (ξ : StackConormalSurjection D.zero Q) : Prop :=
  ∀ (A : ClosedBaseChangeChart D.zero) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t),
    let y := schemePointObject A.t
    let x := (map D.proj).obj y
    let e₀ : map D.zero ⋙ map D.proj = 𝟭 _ :=
      (Pseudofunctor.CoGrothendieck.map_comp_eq D.zero D.proj).symm.trans
        ((congrArg map D.proj_zero).trans (Pseudofunctor.CoGrothendieck.map_id_eq _))
    let m : A.u ⟶ x := eqToHom (Functor.congr_obj e₀ A.u).symm ≫ (map D.proj).map A.arrow
    let V := Q.pullback x
    let s : Γ(V.obj, ⊤) := ((Scheme.Modules.pullbackId x.base).hom.app V.obj).app ⊤
      ((Q.pullbackIso x).hom.app (op (Over.mk (𝟙 x))) (D.universal.1 (op y)))
    ∀ θ : Γ(V.dual.obj, ⊤),
      let l : V.obj ⟶ 𝟙_ x.base.Modules := (ρ_ V.obj).inv ≫
        MonoidalClosed.uncurry (A := V.obj) (X := 𝟙_ x.base.Modules)
          (Y := 𝟙_ x.base.Modules) ((Scheme.Modules.unitHomEquivTop V.dual.obj).symm θ)
      let e := dualPullbackIsoOfIso m.base V (Q.pullback A.u) (stackFiniteLocallyFree_trans Q m)
      ∃ σ : Γ(A.immersion.ker.sheaf, ⊤),
        A.immersion.ker.sheafι.app ⊤ σ = l.app ⊤ s ∧
        (ξ.map A hA).app ⊤ (e.hom.app ⊤ (Scheme.Hom.pullbackSections m.base V.dual.obj ⊤ θ)) =
          Scheme.Modules.Hom.app A.immersion.conormalObjIsoPullbackKer.inv ⊤
            (Scheme.Hom.pullbackSections A.immersion A.immersion.ker.sheaf ⊤ σ)

theorem verticalImageIdeal {U T : Scheme.{u}} (j : U ⟶ T)
    (V : FiniteLocallyFreeSheaf T) (t : Γ(V.obj, ⊤))
    (test : ∀ (S : Scheme.{u}) (g : S ⟶ T),
      (Scheme.Modules.pullback g).map ((Scheme.Modules.unitHomEquivTop V.obj).symm t) = 0 ↔
        ∃ k : S ⟶ U, k ≫ j = g) :
    ∃ q : V.dual.obj ⟶ j.ker.sheaf, Epi q ∧ q ≫ j.ker.sheafι = verticalEvaluation V t := by
  let s := (Scheme.Modules.unitHomEquivTop V.obj).symm t
  let d := verticalEvaluation V t
  have : V.dual.obj.IsQuasicoherent := ((FiniteLocallyFreeSheaf.toQuasicoherent _).obj V.dual).property
  let I := d.imageIdealSheaf
  have h (S : Scheme.{u}) (g : S ⟶ T) :
      (∃ k : S ⟶ I.subscheme, k ≫ I.subschemeι = g) ↔
      ∃ k : S ⟶ U, k ≫ j = g :=
    ((AlgebraicGeometry.Scheme.scheme_vanishing_representation T V.obj V.property s).2 S g).1.trans
      (test S g)
  have hi : I = j.ker := by
    apply le_antisymm
    · obtain ⟨k,hk⟩ := (h _ j).mpr ⟨𝟙 _, Category.id_comp _⟩
      simpa only [hk, Scheme.IdealSheafData.ker_subschemeι] using k.le_ker_comp I.subschemeι
    · obtain ⟨k,hk⟩ := (h _ I.subschemeι).mp ⟨𝟙 _, Category.id_comp _⟩
      simpa only [hk, Scheme.IdealSheafData.ker_subschemeι] using k.le_ker_comp j
  rw [← hi]
  exact ⟨d.toImageIdealSheaf, Scheme.Modules.Hom.epi_toImageIdealSheaf d, d.toImageIdealSheaf_ι⟩

abbrev verticalRestriction {x y : W.toSchPseudofunctor.CoGrothendieck}
    (m : x ⟶ y) (j : x.base ⟶ y.base) [AlgebraicGeometry.IsClosedImmersion j] (hm : j = m.base)
    (q : (Q.pullback y).dual.obj ⟶ j.ker.sheaf) :
    (Q.pullback x).dual.obj ⟶ j.conormal.obj :=
  (dualPullbackIsoOfIso m.base _ _ (stackFiniteLocallyFree_trans Q m)).inv ≫
    (Scheme.Modules.pullbackCongr hm.symm).hom.app _ ≫
    (Scheme.Modules.pullback j).map q ≫ j.conormalObjIsoPullbackKer.inv

open Scheme.Modules
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
local notation "δ(" Q "," f ")" => dualPullbackIsoOfIso ((f).base)
  _ _ (stackFiniteLocallyFree_trans Q f)

theorem verticalDualSquare {x' x y' y : W.toSchPseudofunctor.CoGrothendieck}
    (Q : StackFiniteLocallyFreeModule W) (a : x' ⟶ x) (b : y' ⟶ y) (m : x ⟶ y) (n : x' ⟶ y')
    (h : a ≫ m = n ≫ b) (w : n.base ≫ b.base = a.base ≫ m.base) :
    (pullback a.base).map δ(Q,m).hom ≫ δ(Q,a).hom =
      (pullbackComp a.base m.base).hom.app (Q.pullback y).dual.obj ≫
      (pullbackCongr w.symm).hom.app _ ≫ (pullbackComp n.base b.base).inv.app _ ≫
      (pullback n.base).map δ(Q,b).hom ≫ δ(Q,n).hom := by
  apply (cancel_epi ((pullbackComp a.base m.base).inv.app (Q.pullback y).dual.obj)).mp
  rw [Iso.inv_hom_id_app_assoc, ← dualPullbackIsoOfIso_trans_comp, ← dualPullbackIsoOfIso_trans_comp]
  exact (HodgeAtoms.dualPullbackIsoOfIso_congr (congrArg (fun k : x' ⟶ y => k.base) h)
    _ _ _ _ (HodgeAtoms.stackFiniteLocallyFree_trans_congr Q h)).symm

attribute [local irreducible] Scheme.Modules.pullbackComp Scheme.Modules.pullbackCongr
  dualPullbackIsoOfIso stackFiniteLocallyFree_trans Scheme.Modules.pullback
theorem verticalRestriction_naturality {x' x y' y : W.toSchPseudofunctor.CoGrothendieck}
    (a : x' ⟶ x) (b : y' ⟶ y) (m : x ⟶ y) (n : x' ⟶ y')
    (h : a ≫ m = n ≫ b) (j : x.base ⟶ y.base) (k : x'.base ⟶ y'.base)
    [AlgebraicGeometry.IsClosedImmersion j] [AlgebraicGeometry.IsClosedImmersion k]
    (hm : j = m.base) (hn : k = n.base) (sq : IsPullback k a.base b.base j)
    (q : (Q.pullback y).dual.obj ⟶ j.ker.sheaf)
    (q' : (Q.pullback y').dual.obj ⟶ k.ker.sheaf)
    (he : (pullback b.base).map (q ≫ j.ker.sheafι) ≫ (pullbackObjUnitIso b.base).hom =
      δ(Q,b).hom ≫ q' ≫ k.ker.sheafι) :
    (pullback a.base).map (verticalRestriction m j hm q) ≫ conormalCartesianMap sq =
      δ(Q,a).hom ≫ verticalRestriction n k hn q' := by
  subst j k
  let t := m.base.ker.pullbackSheafHom b.base ≫
    eqToHom (congrArg Scheme.IdealSheafData.sheaf
      (Scheme.IdealSheafData.ker_eq_comap_of_isPullback m.base sq).symm)
  have ht : t ≫ n.base.ker.sheafι =
      (pullback b.base).map m.base.ker.sheafι ≫ (pullbackObjUnitIso b.base).hom := by
    have aux {T : Scheme.{u}} {I J : T.IdealSheafData} (e : I = J) :
        eqToHom (congrArg Scheme.IdealSheafData.sheaf e) ≫ J.sheafι = I.sheafι := by
      subst J; exact Category.id_comp _
    unfold t
    erw [Category.assoc, aux (Scheme.IdealSheafData.ker_eq_comap_of_isPullback m.base sq).symm, Scheme.IdealSheafData.pullbackSheafHom_sheafι]
  have hq : (pullback b.base).map q ≫ t = δ(Q,b).hom ≫ q' := by
    apply (cancel_mono n.base.ker.sheafι).mp
    erw [Category.assoc, ht, ← Category.assoc, ← Functor.map_comp, Category.assoc]
    exact he
  apply (cancel_epi ((pullback a.base).map δ(Q,m).hom)).mp
  erw [← Category.assoc _ δ(Q,a).hom, verticalDualSquare Q a b m n h sq.w]
  have hc {U T : Scheme.{u}} (i : U ⟶ T) : pullbackCongr (rfl : i = i) = Iso.refl _ := by simp [pullbackCongr]
  simp only [verticalRestriction, hc, Iso.refl_hom, NatTrans.id_app,
    Category.id_comp, conormalCartesianMap_eq, Functor.map_comp, Category.assoc]
  erw [← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp,
    ← Category.assoc ((pullback a.base).map m.base.conormalObjIsoPullbackKer.inv),
    ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_assoc]
  have r1 := (pullbackComp a.base m.base).hom.naturality q
  have r2 := (pullbackCongr sq.w.symm).hom.naturality q
  have r3 := (pullbackComp n.base b.base).inv.naturality q
  erw [← Category.assoc, r1, Category.assoc ((pullbackComp a.base m.base).hom.app _), ← Category.assoc ((pullback (a.base ≫ m.base)).map q),
    r2, Category.assoc ((pullbackCongr sq.w.symm).hom.app _), ← Category.assoc ((pullback (n.base ≫ b.base)).map q), r3, Category.assoc ((pullbackComp n.base b.base).inv.app _)]
  have r4 := congrArg (pullback n.base).map hq
  unfold t at r4
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at r4
  erw [← Category.assoc ((pullback n.base).map (m.base.ker.pullbackSheafHom b.base)),
    ← Category.assoc ((pullback n.base).map ((pullback b.base).map q)), r4,
    Category.assoc ((pullback n.base).map δ(Q,b).hom)]

theorem verticalChartArrow_naturality (A' A : ClosedBaseChangeChart D.zero)
    (a : A'.u ⟶ A.u) (b : schemePointObject A'.t ⟶ schemePointObject A.t)
    (h : (map D.zero).map a ≫ A.arrow = A'.arrow ≫ b) :
    a ≫ verticalChartArrow D A = verticalChartArrow D A' ≫ (map D.proj).map b := by
  let e₀ : map D.zero ⋙ map D.proj = 𝟭 _ :=
    (Pseudofunctor.CoGrothendieck.map_comp_eq D.zero D.proj).symm.trans
      ((congrArg map D.proj_zero).trans (Pseudofunctor.CoGrothendieck.map_id_eq _))
  have aux (G : W.toSchPseudofunctor.CoGrothendieck ⥤ W.toSchPseudofunctor.CoGrothendieck)
      (e : G = 𝟭 _) : a ≫ eqToHom (Functor.congr_obj e A.u).symm =
      eqToHom (Functor.congr_obj e A'.u).symm ≫ G.map a := by subst G; simp
  have he := aux _ e₀
  rw [Functor.comp_map] at he
  change a ≫ eqToHom (Functor.congr_obj e₀ A.u).symm ≫ _ =
    (eqToHom (Functor.congr_obj e₀ A'.u).symm ≫ _) ≫ _
  erw [← Category.assoc, he, Category.assoc, Category.assoc,
    ← Functor.map_comp, h, Functor.map_comp]

theorem verticalRestriction_apply {x y : W.toSchPseudofunctor.CoGrothendieck}
    (m : x ⟶ y) (j : x.base ⟶ y.base) [AlgebraicGeometry.IsClosedImmersion j] (hm : j = m.base)
    (q : (Q.pullback y).dual.obj ⟶ j.ker.sheaf) (θ : Γ((Q.pullback y).dual.obj, ⊤)) :
    (verticalRestriction m j hm q).app ⊤ (δ(Q,m).hom.app ⊤
        (Scheme.Hom.pullbackSections m.base (Q.pullback y).dual.obj ⊤ θ)) =
      Scheme.Modules.Hom.app j.conormalObjIsoPullbackKer.inv ⊤
        (Scheme.Hom.pullbackSections j j.ker.sheaf ⊤ (q.app ⊤ θ)) := by
  subst j
  have h : δ(Q,m).hom ≫ verticalRestriction m m.base rfl q =
      (pullback m.base).map q ≫ m.base.conormalObjIsoPullbackKer.inv := by
    unfold verticalRestriction
    erw [Iso.hom_inv_id_assoc]
    simp [pullbackCongr]
  exact (congrArg (fun f => Scheme.Modules.Hom.app f ⊤
    (Scheme.Hom.pullbackSections m.base (Q.pullback y).dual.obj ⊤ θ)) h).trans
      (congrArg (fun t => Scheme.Modules.Hom.app m.base.conormalObjIsoPullbackKer.inv ⊤ t)
        (Scheme.Hom.pullbackSections_naturality m.base _ ⊤ q θ))

theorem exists_bundleVerticalConormal :
    ∃ ξ : StackConormalSurjection D.zero Q, BundleVerticalConormal D ξ := by
  have ideal (A : ClosedBaseChangeChart D.zero) :=
    verticalImageIdeal A.immersion (Q.pullback ((map D.proj).obj (schemePointObject A.t)))
      (verticalSection D (schemePointObject A.t)) (verticalZeroTest D A)
  choose q hq using ideal
  let f (A : ClosedBaseChangeChart D.zero) := verticalRestriction (verticalChartArrow D A)
    A.immersion (verticalChartArrow_base D A).symm (q A)
  have epi (A : ClosedBaseChangeChart D.zero) : Epi (f A) := by
    have : Epi (q A) := (hq A).1
    unfold f verticalRestriction
    infer_instance
  refine ⟨⟨fun A _ => f A, fun A _ => epi A, ?_⟩, ?_⟩
  · intro A' A _ _ a b h sq
    refine verticalRestriction_naturality a ((map D.proj).map b) _ _
      (verticalChartArrow_naturality D A' A a b h) _ _ _ _ sq (q A) (q A') ?_
    erw [(hq A).2, (hq A').2]
    exact verticalEvaluation_baseChange _ _ _ (stackFiniteLocallyFree_trans Q ((map D.proj).map b))
      _ _ (verticalSection_naturality D b)
  · intro A _ y x e₀ m V s θ l e
    refine ⟨(q A).app ⊤ θ, ?_, ?_⟩
    · exact (congrArg (fun t => Scheme.Modules.Hom.app t ⊤ θ) (hq A).2).trans
        (verticalEvaluation_apply V s θ)
    · exact verticalRestriction_apply (verticalChartArrow D A) A.immersion
        (verticalChartArrow_base D A).symm (q A) θ

end HodgeAtoms.Stack
