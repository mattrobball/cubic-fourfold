module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.descended_moving_bundle.vertical_conormal
public import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_module_direct_sum_public.stackFiniteLocallyFree_biprod
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.conormal_square_map
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_embedding
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_vistoli_cone_equivalence.biprod_projection
import HodgeAtoms.Nodes.«def».chow.refined_gysin_flat_helpers.zero_fibre
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.closed_immersion_fibrewise_fully_faithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.separating_gysin

import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_zero_section_gysin_commutes.tower_projection
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.chart_comparison
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_regular_specialization.graded_points
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_first
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_second
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_atlas
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_expand
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_coordinates
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.first_projection
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_paste_chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.divisor_transfer.regular_flat
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.zero_vertical_eval
public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack Opposite
open Pseudofunctor.CoGrothendieck (map)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
namespace Stack
/-- On a framed affine chart the cone of the composite contains every bundle
point whose second projection is represented by a point of the original cone. -/
theorem coneSpecialization_zeroChart {F M : StackInGroupoids.{0}} {hM : IsDeligneMumford M}
    {r : ℕ} {Q : StackFiniteLocallyFreeModule M}
    (D : AlgebraicVectorBundleTotalSpaceZeroSection M hM r Q)
    {w : StackInGroupoids.Hom F M} {z : StackInGroupoids.Hom F D.total}
    (hz : z = w.vcomp D.zero) {N : StackFiniteLocallyFreeModule F}
    (ν : StackConormalSurjection w N)
    (ξ : StackConormalSurjection D.zero Q) (hξ : BundleVerticalConormal D ξ) :
    let E := stackFiniteLocallyFree_pullback w Q
    let Y := stackFiniteLocallyFree_pullback (𝟙 F.toSchPseudofunctor) N
    let L := stackFiniteLocallyFree_biprod E Y
    ∀ (lam : StackConormalSurjection z L)
          (_ : ∀ (A : ClosedBaseChangeChart z) (hA : IsRepresentableWith (HoldsViaSome @Smooth) A.t),
      let e : map z = map w ⋙ map D.zero :=
        (congrArg map hz).trans (Pseudofunctor.CoGrothendieck.map_comp_eq w D.zero)
      let m := eqToHom (Functor.congr_obj e A.u).symm ≫ A.arrow
      let n := eqToHom (Functor.congr_obj ((Pseudofunctor.CoGrothendieck.map_comp_eq D.zero D.proj).symm.trans
        ((congrArg map D.proj_zero).trans (Pseudofunctor.CoGrothendieck.map_id_eq _))) ((map w).obj A.u)).symm ≫
        (map D.proj).map m
      let X := (stackFiniteLocallyFree_pullback w Q).pullback A.u
      let Y := (stackFiniteLocallyFree_pullback (𝟙 F.toSchPseudofunctor) N).pullback A.u
      (∀ (C : ClosedBaseChangeChart D.zero) (hC : IsRepresentableWith (HoldsViaSome @Smooth) C.t)
        (a : (map w).obj A.u ⟶ C.u) (b : schemePointObject A.t ⟶ schemePointObject C.t)
        (_ : (map D.zero).map a ≫ C.arrow = m ≫ b)
        (sq : A.immersion ≫ b.base = a.base ≫ C.immersion),
        (dualPullbackIsoOfIso a.base _ _ (stackFiniteLocallyFree_trans Q a)).hom ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.fst : X ⊞ Y ⟶ X).op).hom ≫ lam.map A hA =
          (Scheme.Modules.pullback a.base).map (ξ.map C hC) ≫ @conormalSquareMap _ _ _ _ _ _ _ _ (ClosedBaseChangeChart.immersion_closed _) (ClosedBaseChangeChart.immersion_closed A) sq) ∧
      (∀ (B : ClosedBaseChangeChart w) (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
        (a : A.u ⟶ B.u) (b : (map D.proj).obj (schemePointObject A.t) ⟶ schemePointObject B.t)
        (_ : (map w).map a ≫ B.arrow = n ≫ b)
        (sq : A.immersion ≫ b.base = a.base ≫ B.immersion),
        (dualPullbackIsoOfIso a.base _ _ (stackFiniteLocallyFree_trans N a)).hom ≫
          (FiniteLocallyFreeSheaf.dualFunctor.map (biprod.snd : X ⊞ Y ⟶ Y).op).hom ≫ lam.map A hA =
          (Scheme.Modules.pullback a.base).map (ν.map B hB) ≫ @conormalSquareMap _ _ _ _ _ _ _ _ (ClosedBaseChangeChart.immersion_closed _) (ClosedBaseChangeChart.immersion_closed A) sq))
      (B : ClosedBaseChangeChart w) [IsAffine B.T] [IsAffine B.u.base]
      (_ : IsRepresentableWith (HoldsViaSome @Etale) B.t)
      (hB : IsRepresentableWith (HoldsViaSome @Smooth) B.t)
      {σ : Type} [Fintype σ] (_ : Module.Basis σ Γ(B.T, ⊤) (Q.carrier.val.obj (op (schemePointObject B.t)))),
    ∃ (P : Scheme.{0}) (v : StackInGroupoids.Hom (schemeStack P) D.total)
      (δ : (map z).obj B.u ⟶ schemePointObject v)
      (hδ : AlgebraicGeometry.IsClosedImmersion (show B.u.base ⟶ P from δ.base))
      (term : Nonempty (IsTerminal (CostructuredArrow.mk δ))),
      let A : ClosedBaseChangeChart z := ⟨P,v,B.u,δ,hδ,term⟩
      IsRepresentableWith (HoldsViaSome @Etale) v ∧
      ∀ (hA : IsRepresentableWith (HoldsViaSome @Smooth) v)
        (x : F.toSchPseudofunctor.CoGrothendieck) [IsAffine x.base] (f : x ⟶ B.u)
        (c : Over.mk f.base ⟶ Over.mk B.immersion.normalConeToBase)
        (t : L.carrier.val.obj (op x)),
        (stackFiniteLocallyFree_biprod_snd E Y).val.app (op x) t =
          bundleChartSection Y f (c ≫ normalConeToTotalSpace B.immersion (N.pullback B.u) (ν.map B hB)) →
        ∃ d : Over.mk f.base ⟶ Over.mk A.immersion.normalConeToBase,
          bundleChartSection L f (d ≫ normalConeToTotalSpace A.immersion (L.pullback B.u) (lam.map A hA)) = t := by
  intro E Y L lam law B _ _ ht hB σ _ b
  obtain ⟨v,he,l,k,hl,hk,hi,hterm,ret,hu⟩ := coneSpecialization_zeroAtlas D B.t ht b
  obtain ⟨δ,hδ,term,hd,hm,hn⟩ := coneSpecialization_zeroPasteChart D hz B v k hi hterm l ret
  let P := Spec (.of (MvPolynomial σ Γ(B.T, ⊤)))
  let A : ClosedBaseChangeChart z := ⟨P,v,B.u,δ,hδ,term⟩
  let C : ClosedBaseChangeChart D.zero := ⟨P,v,schemePointObject B.t,k,hi,hterm⟩
  refine ⟨P,v,δ,hδ,term,he,?_⟩
  intro hA x _ f c t hts
  let y := (map w).obj x
  have : IsAffine ((map w).obj x).base := ‹IsAffine x.base›
  have : IsAffine (schemePointObject B.t).base := ‹IsAffine B.T›
  have : IsAffine C.T := inferInstanceAs (IsAffine P)
  have : IsAffine C.u.base := ‹IsAffine B.T›
  have : IsAffine y.base := ‹IsAffine x.base›
  have : IsAffine (Over.mk f.base).left := ‹IsAffine x.base›
  let f' := (map w).map f ≫ B.arrow
  let e := (Pseudofunctor.CoGrothendieck.map_comp_eq D.zero D.proj).symm.trans
    ((congrArg map D.proj_zero).trans (Pseudofunctor.CoGrothendieck.map_id_eq _))
  let m := eqToHom (Functor.congr_obj e C.u).symm ≫ (map D.proj).map k
  let α := fun i : σ => (Scheme.ΓSpecIso (.of (MvPolynomial σ Γ(B.T, ⊤)))).inv (MvPolynomial.X i)
  obtain ⟨u,r,hex,hval⟩ := coneSpecialization_zeroExpand Q b l m ret f' α
    ((stackFiniteLocallyFree_biprod_fst E Y).val.app (op x) t)
  have hkl : (show B.T ⟶ P from k.base) ≫ l.base = 𝟙 _ := by
    have h : m.base ≫ l.base = 𝟙 B.T := congrArg (fun a => a.base) ret
    have aux {a b : M.toSchPseudofunctor.CoGrothendieck} (h : a = b) :
        (eqToHom h).base = eqToHom (congrArg (fun k => k.base) h) := by subst h; rfl
    change ((eqToHom (Functor.congr_obj e C.u).symm).base ≫ k.base) ≫ l.base = _ at h
    erw [aux,eqToHom_refl,Category.id_comp] at h
    exact h
  have sq : A.immersion ≫ l.base = 𝟙 B.u.base ≫ B.immersion := by
    change δ.base ≫ l.base = _
    rw [hd,Category.assoc,hkl,Category.comp_id,Category.id_comp]
  let c' : (Over.map (𝟙 B.u.base)).obj (Over.mk f.base) ⟶ Over.mk B.immersion.normalConeToBase :=
    Over.homMk c.left (by rw [Over.w]; exact (Category.comp_id f.base).symm)
  obtain ⟨d,β,hβ,hzero,hval',hlin⟩ := coneSpecialization_zeroCoordinates B.immersion
    (σ := σ) A.immersion C.immersion l.base hk hl hd sq (Over.mk f.base) c' r
  have hor := (law A hA).2 B hB (𝟙 B.u) l
    (by rw [(map w).map_id,Category.id_comp]; exact hn.symm) sq
  refine ⟨d,coneSpecialization_zeroSecond E N f sq (ν.map B hB) (lam.map A hA) hor
    c c' rfl d hlin t hts ?_⟩
  have sv : A.immersion ≫ 𝟙 P = B.arrow.base ≫ C.immersion := (Category.comp_id _).trans hd
  have ver := (law A hA).1 C hA B.arrow (𝟙 _) (hm.trans (Category.comp_id _).symm) sv
  obtain ⟨u',hu',hform⟩ := coneSpecialization_zeroFirst w Q L
    (stackFiniteLocallyFree_biprod_fst E Y) f B.arrow sv (ξ.map C hA) (lam.map A hA)
    (by rw [stackFiniteLocallyFree_pullbackHom_biprod_fst]; exact ver) d
  refine hu'.trans ?_
  have eq := coneSpecialization_zeroVertical D ξ hξ C hA A.immersion B.arrow.base sv
    y f.base f' rfl d u β hzero (by simp only [hβ]; exact hu.trans hex) u' (by
      exact hform.trans (Category.id_comp _).symm)
  simp only [hval'] at eq
  exact eq.trans hval
end Stack
end HodgeAtoms
