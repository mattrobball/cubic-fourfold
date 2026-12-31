module

public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
public import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import HodgeAtoms.Nodes.«def».stack_layer.marked_curve_families.is_stack.fppf_recognition.etale_locally.smooth_etale_section
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.stack_two_fibre_products_public.twoFibreProductComm
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.expected_dimension_and_chow_degree.cone_dimension.atlas_facts
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_trivialization
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_surjective
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_derived_flat_base_change_iso.scheme_projection_map
import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle_locally_split_source
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_first_projection.two_fibre_product_fst_is_representable_with

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

universe u
set_option backward.isDefEq.respectTransparency false
local notation "St[" X "]" => StackInGroupoids.toSchPseudofunctor X

/-- Combine local étale sections of a smooth surjection into one cover. -/
theorem verticalEtaleSectionCover {E B : Scheme.{u}} (π : E ⟶ B) [Smooth π] [Surjective π] :
    ∃ (U : Scheme.{u}) (s : U ⟶ E), Etale (s ≫ π) ∧ Surjective (s ≫ π) := by
  classical
  choose x hx using π.surjective
  choose W hW hEt w hw σ hσ using fun u : B => exists_etale_section_of_smooth π (x u)
  have hs : Limits.Sigma.desc σ ≫ π = Limits.Sigma.desc hW := by
    refine Limits.Sigma.hom_ext _ _ fun u => ?_
    simp [hσ]
  refine ⟨∐ W,Limits.Sigma.desc σ,?_⟩
  rw [hs]
  exact ⟨IsZariskiLocalAtSource.sigmaDesc (P := @Etale) hEt,
    ⟨fun u => ⟨Limits.Sigma.ι W u (w u), by
      rw [← Scheme.Hom.comp_apply, Limits.Sigma.ι_comp_desc, hw, hx]⟩⟩⟩

/-- Transport a scheme atlas to another base on which the classifying maps agree. -/
theorem verticalProductEtaleCover
    {S B U X : Scheme.{u}} {Y M Q D : StackInGroupoids.{u}}
    {k : StackInGroupoids.Hom Y Q} {f : StackInGroupoids.Hom Y (schemeStack S)}
    {q : StackInGroupoids.Hom Q D} {t : StackInGroupoids.Hom (schemeStack S) D}
    {j : StackInGroupoids.Hom M Q} {p : StackInGroupoids.Hom M (schemeStack B)}
    {c : StackInGroupoids.Hom (schemeStack B) D}
    (hY : IsTwoCartesian k f q t) (hM : IsTwoCartesian j p q c)
    (a : StackInGroupoids.Hom (schemeStack X) Y)
    (ha : IsRepresentableWith (HoldsViaSome @Etale) a)
    (has : IsRepresentableWith (HoldsViaSome @Surjective) a)
    (w : StackInGroupoids.Hom (schemeStack U) (schemeStack B))
    (hw : IsRepresentableWith (HoldsViaSome @Etale) w)
    (hws : IsRepresentableWith (HoldsViaSome @Surjective) w)
    (b : U ⟶ S) (triv : @Iso (St[schemeStack U] ⟶ St[D])
      Pseudofunctor.StrongTrans.homCategory ((schemeStackMap b).vcomp t) (w.vcomp c)) :
    ∃ (g : X ⟶ S) (_ : schemeStackMap g = a.vcomp f)
      (z : StackInGroupoids.Hom (schemeStack (Limits.pullback g b)) M),
      IsRepresentableWith (HoldsViaSome @Etale) z ∧
      IsRepresentableWith (HoldsViaSome @Surjective) z ∧
      Nonempty (@Iso (St[schemeStack (Limits.pullback g b)] ⟶ St[schemeStack B])
        Pseudofunctor.StrongTrans.homCategory (z.vcomp p)
        ((schemeStackMap (Limits.pullback.snd g b)).vcomp w)) := by
  let y : St[schemeStack U] ⟶ St[schemeStack S] := schemeStackMap b
  let R := twoFibreProductStack f y
  let L := twoFibreProductStack p w
  let π : St[L] ⟶ St[M] := TauCeti.Stack.twoFiberProduct.fst.{u+1,u} p w
  let σ : St[L] ⟶ St[schemeStack U] := TauCeti.Stack.twoFiberProduct.snd.{u+1,u} p w
  let ρ : St[R] ⟶ St[schemeStack U] := TauCeti.Stack.twoFiberProduct.snd.{u+1,u} f y
  have hm := isTwoCartesian_paste_left hM (stackTwoFibreProductCartesianCell p w).1 rfl rfl
  have hy := isTwoCartesian_paste_left hY (stackTwoFibreProductCartesianCell f y).1 rfl rfl
  obtain ⟨e,he,⟨m,hm'⟩,_⟩ := exists_apex_equivalence_both_edges
    (isTwoCartesian_of_iso_bottom triv hy) hm
  have es : (e : St[R] ⟶ St[L]) ≫ σ ≅ ρ := Pseudofunctor.StrongTrans.isoMk
    (fun x => @asIso _ _ _ _ (m.app x) (hm' x)) (fun {_ _} h => m.naturality h)
  have he' : e.IsFiberwiseEquiv := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun V => he (op V)
  have hee : IsRepresentableWith (HoldsViaSome @Etale) e :=
    isRepresentableWith_of_fiberwiseEquiv_holdsViaSome (P := @Etale) (fun _ => inferInstance) e he'
  have hes : IsRepresentableWith (HoldsViaSome @Surjective) e :=
    isRepresentableWith_of_fiberwiseEquiv_holdsViaSome (P := @Surjective) (fun _ => inferInstance) e he'
  have hπ := twoFiberProductFst_isRepresentableWith_gen p w M.isGroupoid (schemeStack U).isGroupoid hw
  have hπs := twoFiberProductFst_isRepresentableWith_gen p w M.isGroupoid (schemeStack U).isGroupoid hws
  obtain ⟨g,hg⟩ := exists_schemeStackMap_eq_vcomp f a
  have hsq := schemePullbackIsTwoCartesian (IsPullback.of_hasPullback g b)
  rw [hg] at hsq
  obtain ⟨cell,hcell⟩ := hsq.exists_lift_isEquivalence
  let l : StackInGroupoids.Hom (schemeStack (Limits.pullback g b)) (twoFibreProductStack (a.vcomp f) y) :=
    TauCeti.Stack.twoFiberProduct.lift.{u+1,u} (a.vcomp f) y
      (schemeStackMap (Limits.pullback.fst g b)) (schemeStackMap (Limits.pullback.snd g b)) cell
  have hl : l.IsFiberwiseEquiv := (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun V => hcell (op V)
  have hle : IsRepresentableWith (HoldsViaSome @Etale) l :=
    isRepresentableWith_of_fiberwiseEquiv_holdsViaSome (P := @Etale) (fun _ => inferInstance) l hl
  have hls : IsRepresentableWith (HoldsViaSome @Surjective) l :=
    isRepresentableWith_of_fiberwiseEquiv_holdsViaSome (P := @Surjective) (fun _ => inferInstance) l hl
  let d : St[twoFibreProductStack (a.vcomp f) y] ⟶ St[R] := twoFiberProductCompMap f a y
  obtain ⟨hd,hds⟩ := twoFiberProductCompMap_isRepresentableWith (f := f) ha has y
  refine ⟨g,hg,l.vcomp (d.vcomp (e.vcomp π)),compositionRepresentableEtale l _ hle
    (compositionRepresentableEtale d _ hd (compositionRepresentableEtale e π hee hπ)),
    compositionRepresentableSurjective l _ hle hls
      (compositionRepresentableSurjective d _ hd hds
        (compositionRepresentableSurjective e π hee hes hπs)),?_⟩
  let paste {A B C D U : SchPseudofunctor.{u}}
      (z : A ⟶ B) (j : B ⟶ C) (p : C ⟶ D) (r : B ⟶ U) (w : U ⟶ D)
      (k : A ⟶ U) (a : j ≫ p ≅ r ≫ w) (e : z ≫ r ≅ k) :
      (z ≫ j) ≫ p ≅ k ≫ w :=
    α_ z j p ≪≫ Bicategory.whiskerLeftIso z a ≪≫ (α_ z r w).symm ≪≫ Bicategory.whiskerRightIso e w
  let E : St[R] ⟶ St[L] := e
  let W : St[schemeStack U] ⟶ St[schemeStack B] := w
  let P : St[M] ⟶ St[schemeStack B] := p
  let eπ := paste E π P σ W ρ (twoFibreProductComm.{u,u+1} P W) es
  let r : St[twoFibreProductStack (a.vcomp f) y] ⟶ St[schemeStack U] := TauCeti.Stack.twoFiberProduct.snd.{u+1,u} (a.vcomp f) y
  let ed := paste d (E ≫ π) P ρ W r eπ (twoFiberProductCompMap_snd_iso f a y)
  exact ⟨paste l (d ≫ E ≫ π) P r W (schemeStackMap (Limits.pullback.snd g b)) ed
    (TauCeti.Stack.twoFiberProduct.liftCompSnd.{u+1,u} (a.vcomp f) y
      (schemeStackMap (Limits.pullback.fst g b)) (schemeStackMap (Limits.pullback.snd g b)) cell)⟩

end HodgeAtoms.Stack
