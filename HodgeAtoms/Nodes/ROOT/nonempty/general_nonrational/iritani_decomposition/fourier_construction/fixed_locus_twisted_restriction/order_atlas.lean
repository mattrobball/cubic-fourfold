module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.coproduct_exchange
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.order_cover
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.sigma_desc
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.dm_etale_atlas_criterion.etale_family_covering_stack_points_is_dm
import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.algebraic_stack_local_on_base.space_rep_etale_descent
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.scheme_stack_map_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.space_rep_comparison_mono
import HodgeAtoms.Nodes.«def».stack_layer.space_representation_iso_over_point
import HodgeAtoms.Nodes.«def».stack_layer.users.chow_quotient.normalization_from_coarse_affine_source_descent_cover_finite.space_rep_of_atlas.comp_scheme_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.shift_preservation.actual_module_action.actual_shift_fundamental_solution_intertwining.section_recursion.virtual_fibre.smooth_cotangent_tor
public import HodgeAtoms.Nodes.«def».stack_layer.representation_projection
import TauCeti.AlgebraicGeometry.Limits.Coproduct
public section
open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option backward.isDefEq.respectTransparency false
/-- Split charts through all complex objects give a single split surjective étale atlas. -/
@[blueprint "HodgeAtoms.bigJFixed_order_atlas"]
theorem bigJFixed_order_atlas {B Z : StackOver S} (hZ : IsSeparatedDMFiniteType Z)
    (q : StackOver.Hom B Z) (I : Type) [Fintype I] [Nonempty I]
    (h : ∀ x : Z.X.toSchPseudofunctor.obj ⟨op S⟩, Z.str x = 𝟙 S →
      ∃ (U : Scheme.{0}) (p : StackInGroupoids.Hom (schemeStack U) Z.X),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
      (∃ a : S ⟶ U, Nonempty ((p.app ⟨op S⟩).toFunctor.obj
        (show ULift.{1} (Discrete (S ⟶ U)) from ⟨⟨a⟩⟩) ≅ x)) ∧
      ∃ R : SpaceRep q.left p,
        Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 U)) ≅ Over.mk R.toBase)) :
    ∃ (U : Scheme.{0}) (p : StackInGroupoids.Hom (schemeStack U) Z.X),
      IsRepresentableWith (HoldsViaSome @Etale) p ∧
      IsRepresentableWith (HoldsViaSome @Surjective) p ∧
      ∃ R : SpaceRep q.left p,
        Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 U)) ≅ Over.mk R.toBase) := by
  classical
  let P : BaseHomProperty.{0} := fun {_ T} f =>
    Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 T)) ≅ Over.mk f)
  obtain ⟨J,U,t,he,hc,hs⟩ := bigJFixed_order_cover hZ
    (fun _ t => ∃ R : SpaceRep q.left t, P R.toBase) h
  obtain ⟨p,hp,hps,⟨α⟩⟩ := etaleFamily_coproduct_atlas hZ.1.1 U t he hc
  refine ⟨∐ U, p, hp, hps, ?_⟩
  let a := fun j => schemeStackMap (Sigma.ι U j)
  have loc (j : J) : ∃ R : SpaceRep q.left ((a j).vcomp p), P R.toBase := by
    obtain ⟨R,hR⟩ := hs j
    exact SpaceRep.iso_congr_point (P := P) (α j).symm R hR
  have et : ∀ j, IsRepresentableWith (HoldsViaSome @Etale) (a j) := fun j =>
    schemeStackMap_representableEtale (Sigma.ι U j)
  obtain ⟨R⟩ := spaceRep_descends_etale_local q.left p U a et (by
    intro x
    obtain ⟨j,u,hu⟩ := ((Scheme.ofArrows_mem_precoverage_iff @IsOpenImmersion).mp
      (sigmaOpenCover U).mem₀).1 x
    change Sigma.ι U j u = x at hu
    let idT := Pseudofunctor.StrongTrans.id (schemeStack (∐ U)).toSchPseudofunctor
    obtain ⟨V,-⟩ := (et j).2.2 (∐ U) idT
    let L := Spec ((U j).residueField u)
    let f := (U j).fromSpecResidueField u
    let c : CategoricalPullback ((a j).app ⟨op L⟩).toFunctor (idT.app ⟨op L⟩).toFunctor :=
      ⟨⟨⟨f⟩⟩, ⟨⟨f ≫ Sigma.ι U j⟩⟩, Iso.refl _⟩
    refine ⟨j,V,Points.mk ⟨L, IsSpecOfField.ofSpec _ (Field.toIsField _), V.pointOf c⟩, ?_⟩
    rw [← hu, ← schemePoint_map, schemePoint_eq, Points.map_mk, Points.map_mk]
    simp only [SpaceRep.toBase_pointOf]
    rfl) (fun j => ⟨(loc j).choose⟩)
  refine ⟨R, ?_⟩
  let D := fun T : Scheme.{0} => Sigma.desc fun _ : I => 𝟙 T
  let b := fun j => yoneda.map (D (U j))
  have localpb (j : J) : ∃ l : yoneda.obj (∐ fun _ : I => U j) ⟶ R.space,
      IsPullback l (b j) R.toBase (yoneda.map (Sigma.ι U j)) := by
    obtain ⟨A,⟨e⟩⟩ := loc j
    obtain ⟨C,d,hd⟩ := spaceRep_comp_schemeStackMap q.left p R (Sigma.ι U j)
    obtain ⟨w,hw⟩ := spaceRep_iso_over_base A C
    let i : yoneda.obj (∐ fun _ : I => U j) ≅ pullback R.toBase (yoneda.map (Sigma.ι U j)) :=
      (Over.forget _).mapIso e ≪≫ w ≪≫ d
    have hi : i.hom ≫ pullback.snd _ _ = b j := by
      change (e.hom.left ≫ w.hom ≫ d.hom) ≫ _ = _
      rw [Category.assoc, Category.assoc, hd, hw]
      exact Over.w e.hom
    refine ⟨i.hom ≫ pullback.fst _ _, IsPullback.of_iso_pullback ⟨?_⟩ i rfl hi⟩
    rw [Category.assoc, pullback.condition, ← Category.assoc, hi]
  choose l hl using localpb
  obtain ⟨k,hk⟩ := bigJFixed_coproduct_exchange U I
  let m := fun j => yoneda.map (k j)
  let d := yoneda.map (D (∐ U))
  have hm : ∀ j, IsPullback (m j) (b j) d (yoneda.map (Sigma.ι U j)) :=
    fun j => (hk j).map yoneda
  have sh (T : Scheme.{0}) : Presheaf.IsSheaf Scheme.fppfTopology (yoneda.obj T) :=
    (isSheaf_iff_isSheaf_of_type _ _).mpr
      (GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _)
  have sr := R.isAlgebraicSpace.isSheaf
  obtain ⟨f,hf,-⟩ := bigJFixed_sigma_desc U d m b hm sr l
  obtain ⟨g,hg,-⟩ := bigJFixed_sigma_desc U R.toBase l b hl (sh _) m
  refine ⟨Over.isoMk (show yoneda.obj (∐ fun _ : I => ∐ U) ≅ R.space from ⟨f,g,?_,?_⟩) ?_⟩
  · apply (bigJFixed_sigma_desc U d m b hm (sh _) m).unique
    · intro j
      rw [← Category.assoc,hf,hg]
    · intro j
      rw [Category.comp_id]
  · apply (bigJFixed_sigma_desc U R.toBase l b hl sr l).unique
    · intro j
      rw [← Category.assoc,hg,hf]
    · intro j
      rw [Category.comp_id]
  · change f ≫ R.toBase = d
    apply (bigJFixed_sigma_desc U d m b hm (sh _) (fun j => b j ≫ yoneda.map (Sigma.ι U j))).unique
    · intro j
      rw [← Category.assoc,hf,(hl j).w]
    · exact fun j => (hm j).w
end HodgeAtoms
