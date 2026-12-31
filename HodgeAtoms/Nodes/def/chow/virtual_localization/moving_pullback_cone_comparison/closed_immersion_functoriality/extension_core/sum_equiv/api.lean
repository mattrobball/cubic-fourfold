module

public import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_bundle_stack_splitting.section_product_projections
public import HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_bundle_stack_splitting.section_product_fibre
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_bundle_stack_splitting.section_classifier
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_cone_comparison.closed_immersion_functoriality.extension_core.section_pair
import HodgeAtoms.Nodes.def.chow.section_stack_equivalences
import HodgeAtoms.Nodes.def.section_elements_precomp.api
import all HodgeAtoms.Nodes.def.bundle_geometry_total_stack_geography
import all HodgeAtoms.Nodes.def.locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open Pseudofunctor.CoGrothendieck (map map_comp_eq)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- The iterated total space classifies a pair of sections, even for a noncanonical choice
of the representing section of the sum. -/
theorem coneSpecialization_sumLift {W : StackInGroupoids.{u}} {hW : IsDeligneMumford W}
    {r c : ℕ} (Q U : StackFiniteLocallyFreeModule W)
    (G : AlgebraicVectorBundleTotalSpaceZeroSection W hW c U)
    {hG : IsDeligneMumford G.total}
    (L : AlgebraicVectorBundleTotalSpaceZeroSection W hW (r + c)
      (stackFiniteLocallyFree_biprod Q U))
    (I : AlgebraicVectorBundleTotalSpaceZeroSection G.total hG r
      (stackFiniteLocallyFree_pullback G.proj Q)) :
    ∃ a : StackInGroupoids.Hom I.total L.total, a.IsFiberwiseEquiv ∧
      a.vcomp L.proj = I.proj.vcomp G.proj ∧
      ∀ x : I.total.toSchPseudofunctor.CoGrothendieck,
        let y := (map a).obj x
        let t := op ((map L.proj).obj y)
        HEq (((stackFiniteLocallyFree_biprod_fst Q U).val.app t)
          (L.universal.1 (op y))) (I.universal.1 (op x)) ∧
        HEq (((stackFiniteLocallyFree_biprod_snd Q U).val.app t)
          (L.universal.1 (op y))) (G.universal.1 (op ((map I.proj).obj x))) := by
  let M := bundleSectionSheaf W (stackFiniteLocallyFree_biprod Q U)
  let R := M.obj ⋙ CategoryTheory.forget AddCommGrpCat
  let P := Q.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  let T := U.carrier.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat
  obtain ⟨v, hv, -, -, hsec⟩ := cartesianBundleSectionStack_represents_explicit W M
  have hv' : (sectionElementsPrecomp (map L.proj).op R v).IsEquivalence := by
    rw [sectionElementsPrecomp_def]
    exact hv
  obtain ⟨φ, hφ⟩ := sectionElementsPrecomp_changeUniversal (map L.proj).op R v L.universal
    hv' L.represents
  obtain ⟨e, ef, es, en, -⟩ := stackFiniteLocallyFree_biprod_sections_equiv Q U
  let d : ∀ z, R.obj z ≃ P.obj z × T.obj z :=
    fun z => (φ.app z).toEquiv.trans (e z)
  have dn {z w} (f : z ⟶ w) (b : R.obj z) :
      d w (R.map f b) = (P.map f (d z b).1, T.map f (d z b).2) := by
    change e w (φ.hom.app w (R.map f b)) = _
    rw [show φ.hom.app w (R.map f b) = R.map f (φ.hom.app z b) from
      ConcreteCategory.congr_hom (φ.hom.naturality f) b]
    exact en f _
  let p : I.total.toSchPseudofunctor ⟶ W.toSchPseudofunctor := I.proj.vcomp G.proj
  have hp : (map p).op = (map I.proj).op ⋙ (map G.proj).op :=
    congrArg Functor.op (map_comp_eq I.proj G.proj)
  obtain ⟨u, hu, coords⟩ := sectionElementsPrecomp_pair (map I.proj).op (map G.proj).op
    (map p).op hp P T R I.universal G.universal I.represents G.represents d dn
  let s := fun x => u.val (op x)
  have hs : ∀ {x y : I.total.toSchPseudofunctor.CoGrothendieck} (f : x ⟶ y),
      s x = R.map ((map p).map f).op (s y) := fun f => (u.property f.op).symm
  let a := cartesianBundleSectionStack_lift M p s hs
  have ha : StackInGroupoids.Hom.IsFiberwiseEquiv (X := I.total) (Y := L.total) a := by
    rw [sectionElementsPrecomp_def] at hu
    let A : I.total.toSchPseudofunctor.CoGrothendieckᵒᵖ ⥤ R.Elements :=
      { obj := fun x => R.elementsMk ((map p).op.obj x) (u.val x)
        map := fun f => Functor.Elements.homMk ((map p).op.map f) (u.property f) }
    have : A.IsEquivalence := hu
    exact cartesianBundleSectionStack_lift_isFiberwiseEquiv M p s hs A (fun _ => rfl) rfl
  refine ⟨a, ha, cartesianBundleSectionStack_lift_proj M p s hs, fun x => ?_⟩
  let y := (map a).obj x
  let z := op ((map L.proj).obj y)
  have carry {b c : W.toSchPseudofunctor.CoGrothendieck} (h : b = c) (w : R.obj (op c)) :
      HEq (d (op b) (R.map (eqToHom h).op w)).1 (d (op c) w).1 ∧
      HEq (d (op b) (R.map (eqToHom h).op w)).2 (d (op c) w).2 := by
    subst h
    rw [show (eqToHom (rfl : b = b)).op = 𝟙 _ from rfl, R.map_id]
    exact ⟨HEq.rfl, HEq.rfl⟩
  have aux : HEq (d z (v.val (op y))).1 (d (op ((map p).obj x)) (s x)).1 ∧
      HEq (d z (v.val (op y))).2 (d (op ((map p).obj x)) (s x)).2 := by
    dsimp only [y, a]
    rw [hsec, cartesianBundleSectionStack_lift_sec]
    exact ⟨(carry _ _).1.trans (carry _ _).1, (carry _ _).2.trans (carry _ _).2⟩
  have hvL : e z (L.universal.1 (op y)) = d z (v.val (op y)) :=
    congrArg (e z) (hφ (op y)).symm
  exact ⟨(heq_of_eq ((ef z _).symm.trans (congrArg Prod.fst hvL))).trans
      (aux.1.trans (coords (op x)).1),
    (heq_of_eq ((es z _).symm.trans (congrArg Prod.snd hvL))).trans
      (aux.2.trans (coords (op x)).2)⟩

end HodgeAtoms.Stack
