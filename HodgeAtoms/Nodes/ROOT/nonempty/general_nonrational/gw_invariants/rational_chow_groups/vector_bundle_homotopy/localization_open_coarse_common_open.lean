module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_open_complement
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.selectedCoarseDenseAffineOpen
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.NumberTheory.NumberField.Basic
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.closed_substack_inclusion_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.localization_open_r_representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.induced_birational.coarse_pullback_iso_of_projection_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_principal_divisor.induced_birational.coarse_chart_projection_equivalence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.coarse_map_point_homeomorphism
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.range_isOpen
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.points_map_continuous
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api
import HodgeAtoms.Nodes.«def».stack_layer.scheme_point.api.schemePoint_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.base_change_comparison_closed_immersion.represented_mono_fibrewise_fully_faithful
import Mathlib.CategoryTheory.MorphismProperty.Representable
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- An invertible modification between vertical composites of strong transformations
between pseudofunctors on schemes gives an isomorphism in the hom-category between
the corresponding bicategorical composites: every component is an isomorphism since
the fibres are groupoids. -/
theorem isoOfStrongTransModification {F G H Y : SchPseudofunctor.{u}}
    {f : F ⟶ G} {g : H ⟶ G} {k : Y ⟶ F} {p : Y ⟶ H}
    (hG : ∀ s, IsGroupoid ↥(G.obj s))
    (m : Pseudofunctor.StrongTrans.Modification (k.vcomp f) (p.vcomp g)) :
    Nonempty ((k ≫ f) ≅ (p ≫ g)) := by
  haveI : ∀ s, IsGroupoid ↥(G.obj s) := hG
  haveI : ∀ s, IsIso (m.app s) := fun s => Cat.Hom₂.isIso_of_isIso_app (m.app s)
  exact ⟨Pseudofunctor.StrongTrans.isoMk (fun s => asIso (m.app s)) (fun f => m.naturality f)⟩

/-- In the localization open setting, the coarse morphism `c` induced by
`r : W ⟶ W̄` restricts over a dense open `O` of the selected dense affine open
of `W̄` to a representable open immersion of dense range: over the coarse open
lying over the complementary open substack, `r` is an equivalence, so the
coarse pullback over that open is an isomorphism and its inverse gives the
common chart. -/
@[blueprint "localization_open_coarse_common_open"]
theorem localizationOpenCoarseCommonOpen
    {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (Z₀ : ClosedSubstack X.X)
    (W : IntegralClosedSubstack (Z₀.openComplement X).1)
    (Wbar : IntegralClosedSubstack X)
    (r : StackOver.Hom (W.W.toStackOver (Z₀.openComplement X).1) (Wbar.W.toStackOver X))
    (hcart : Nonempty (TwoCartesianSquareAt (Wbar.W.inclusionOver X).left
      (Z₀.openComplement X).2.left r.left (W.W.inclusionOver (Z₀.openComplement X).1).left))
    (c : (selectedCoarseDenseAffineOpen (Z₀.openComplement X).1 W).1 ⟶
      (selectedCoarseDenseAffineOpen X Wbar).1)
    (hcmod : Nonempty (Pseudofunctor.StrongTrans.Modification
      ((selectedCoarseDenseAffineOpen (Z₀.openComplement X).1 W).2.1.left.vcomp
        (HodgeAtoms.Stack.ofPresheafHom c.left.hom))
      (r.left.vcomp (selectedCoarseDenseAffineOpen X Wbar).2.1.left))) :
    ∃ (O : Scheme.{u}) (ι : O ⟶ (selectedCoarseDenseAffineOpen X Wbar).2.2.1),
      IsOpenImmersion ι ∧ Nonempty O ∧
      ∃ jU : yoneda.obj O ⟶ (selectedCoarseDenseAffineOpen (Z₀.openComplement X).1 W).1.left.obj,
        (@IsOpenImmersion).presheaf jU ∧ DenseRange (Points.map jU) ∧
        jU ≫ c.left.hom =
          yoneda.map ι ≫ (selectedCoarseDenseAffineOpen X Wbar).2.2.2.1 := by
  classical
  let a := selectedCoarseDenseAffineOpen X Wbar
  let b := selectedCoarseDenseAffineOpen (Z₀.openComplement X).1 W
  have haDM : IsDeligneMumford (Wbar.W.toStackOver X).X := a.2.2.2.2.1
  have haSep : dmFiniteTypeProperStacks.IsSeparatedStack (Wbar.W.toStackOver X) :=
    a.2.2.2.2.2.1
  have haFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (Wbar.W.toStackOver X) :=
    a.2.2.2.2.2.2.1
  have haCoarse : coarseModuliSpaceDMStack (Wbar.W.toStackOver X) haDM haSep haFT
      a.1.left a.2.1.left := a.2.2.2.2.2.2.2.1
  have hbDM : IsDeligneMumford (W.W.toStackOver (Z₀.openComplement X).1).X := b.2.2.2.2.1
  have hbSep : dmFiniteTypeProperStacks.IsSeparatedStack
      (W.W.toStackOver (Z₀.openComplement X).1) := b.2.2.2.2.2.1
  have hbFT : dmFiniteTypeProperStacks.IsFiniteTypeStack
      (W.W.toStackOver (Z₀.openComplement X).1) := b.2.2.2.2.2.2.1
  have hbCoarse : coarseModuliSpaceDMStack (W.W.toStackOver (Z₀.openComplement X).1) hbDM hbSep hbFT
      b.1.left b.2.1.left := b.2.2.2.2.2.2.2.1
  have haJ : (@IsOpenImmersion).presheaf a.2.2.2.1 := a.2.2.2.2.2.2.2.2.2.1
  have haDense : DenseRange (Points.map a.2.2.2.1) := a.2.2.2.2.2.2.2.2.2.2
  have hv : representableOpenImmersion (Wbar.W.toStackOver X).X.toSchPseudofunctor
      (W.W.toStackOver (Z₀.openComplement X).1).X.toSchPseudofunctor r.left :=
    localizationOpenRRepresentable X Z₀ W Wbar r hcart
  obtain ⟨m⟩ := hcmod
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (Wbar.W.toStackOver X).X) :=
    dmFiniteTypeProperStacks.pointsTopology (Wbar.W.toStackOver X).X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (Wbar.W.toStackOver X).toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology (Wbar.W.toStackOver X).X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points (W.W.toStackOver (Z₀.openComplement X).1).X) :=
    dmFiniteTypeProperStacks.pointsTopology (W.W.toStackOver (Z₀.openComplement X).1).X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points
      (W.W.toStackOver (Z₀.openComplement X).1).toOver.left) :=
    dmFiniteTypeProperStacks.pointsTopology (W.W.toStackOver (Z₀.openComplement X).1).X
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points Wbar.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology Wbar.W.toStack
  letI : IrreducibleSpace (dmFiniteTypeProperStacks.points Wbar.W.toStack) := Wbar.irreducible
  letI : IrreducibleSpace (dmFiniteTypeProperStacks.points (Wbar.W.toStackOver X).X) :=
    Wbar.irreducible
  letI : IrreducibleSpace (dmFiniteTypeProperStacks.points (Wbar.W.toStackOver X).toOver.left) :=
    Wbar.irreducible
  obtain ⟨ebar, hebar⟩ := coarseMap_pointsHomeomorph ⟨haDM, haSep, haFT⟩ a.1 a.2.1 haCoarse
  letI : TopologicalSpace (dmFiniteTypeProperStacks.points W.W.toStack) :=
    dmFiniteTypeProperStacks.pointsTopology W.W.toStack
  letI : IrreducibleSpace (dmFiniteTypeProperStacks.points W.W.toStack) := W.irreducible
  letI : IrreducibleSpace
      (dmFiniteTypeProperStacks.points (W.W.toStackOver (Z₀.openComplement X).1).X) :=
    W.irreducible
  letI : IrreducibleSpace
      (dmFiniteTypeProperStacks.points (W.W.toStackOver (Z₀.openComplement X).1).toOver.left) :=
    W.irreducible
  obtain ⟨eW, -⟩ := coarseMap_pointsHomeomorph ⟨hbDM, hbSep, hbFT⟩ b.1 b.2.1 hbCoarse
  haveI : IrreducibleSpace (Points b.1.left.obj) := eW.irreducibleSpace_iff.mp W.irreducible
  let i := Classical.choose (points_map_continuous r.left)
  have hi := (Classical.choose_spec (points_map_continuous r.left)).2
  have hiopen : IsOpen (Set.range i) :=
    representableOpenImmersion_points_range_isOpen r.left hv i hi
  have ho : IsOpen (ebar '' Set.range i) := ebar.isOpenMap _ hiopen
  obtain ⟨v⟩ : Nonempty (dmFiniteTypeProperStacks.points W.W.toStack) := inferInstance
  have hd : DenseRange i := hiopen.dense ⟨i v, v, rfl⟩
  have hcont : Continuous (fun x : a.2.2.1 => Points.map a.2.2.2.1 (schemePoint a.2.2.1 x)) :=
    continuous_iSup_rng (i := a.2.2.1)
      (continuous_iSup_rng (i := a.2.2.2.1) continuous_coinduced_rng)
  let O : a.2.2.1.Opens :=
    ⟨(fun x : a.2.2.1 => Points.map a.2.2.2.1 (schemePoint a.2.2.1 x)) ⁻¹' (ebar '' Set.range i),
      ho.preimage hcont⟩
  have hU : Nonempty O.toScheme := by
    obtain ⟨_, hx, z, rfl⟩ :=
      Dense.inter_open_nonempty (s := Set.range (Points.map a.2.2.2.1)) haDense _ ho
        ⟨ebar (i v), i v, ⟨v, rfl⟩, rfl⟩
    revert hx
    refine Points.ind ?_ z
    intro bb hb
    obtain ⟨s⟩ := (isSpecOfField_subsingleton bb.isSpecOfField).2
    let t : bb.S ⟶ a.2.2.1 := bb.x
    have hpt : schemePoint a.2.2.1 (t s) = Points.mk bb := by
      rw [schemePoint_eq]
      apply Points.sound
      refine ⟨Spec (bb.S.residueField s), ⟨bb.S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        Spec.map (t.residueFieldMap s), bb.S.fromSpecResidueField s, ?_⟩
      exact Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField t s
    rw [← hpt] at hb
    exact ⟨⟨t s, hb⟩⟩
  let jbarO : yoneda.obj O.toScheme ⟶ a.1.left.obj := yoneda.map O.ι ≫ a.2.2.2.1
  have hjO : (@IsOpenImmersion).presheaf jbarO := by
    have : MorphismProperty.IsStableUnderComposition @IsOpenImmersion.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    have : (MorphismProperty.presheaf @IsOpenImmersion.{u}).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition (F := yoneda)
        (P := @IsOpenImmersion.{u})
    exact MorphismProperty.comp_mem _ _ _
      (MorphismProperty.relative_map (F := yoneda) (P := @IsOpenImmersion.{u})
        (inferInstance : IsOpenImmersion O.ι)) haJ
  have hsub : ∀ x : O.toScheme,
      Points.map jbarO (schemePoint O.toScheme x) ∈ ebar '' Set.range i := by
    intro x
    rw [show jbarO = yoneda.map O.ι ≫ a.2.2.2.1 from rfl, pointsMap_comp, schemePoint_map]
    exact x.property
  have hff : ∀ T : Scheme.{u},
      ((r.left.app ⟨op T⟩).toFunctor).Faithful ∧ ((r.left.app ⟨op T⟩).toFunctor).Full := by
    intro T
    refine representedMono_fibrewise_fullyFaithful r.left (fun T t => ?_) T
    obtain ⟨R, U, e, hopen⟩ := hv.2.2 T t
    refine ⟨R, ?_⟩
    have hmono : Mono (e.inv ≫ R.toBase) := by
      haveI : IsOpenImmersion (yoneda.preimage (e.inv ≫ R.toBase)) := hopen
      have heq : yoneda.map (yoneda.preimage (e.inv ≫ R.toBase)) = e.inv ≫ R.toBase :=
        CategoryTheory.Functor.map_preimage yoneda (e.inv ≫ R.toBase)
      rw [← heq]
      infer_instance
    refine ⟨fun {Q} aa bb hh => ?_⟩
    haveI : Mono (e.inv ≫ R.toBase) := hmono
    have h2 : aa ≫ e.hom = bb ≫ e.hom := by
      apply (cancel_mono (e.inv ≫ R.toBase)).mp
      calc (aa ≫ e.hom) ≫ (e.inv ≫ R.toBase)
          = aa ≫ (e.hom ≫ e.inv) ≫ R.toBase := by
            rw [Category.assoc, Category.assoc]
        _ = aa ≫ R.toBase := by
          rw [CategoryTheory.Iso.hom_inv_id, CategoryTheory.Category.id_comp]
        _ = bb ≫ R.toBase := hh
        _ = bb ≫ (e.hom ≫ e.inv) ≫ R.toBase := by
          rw [CategoryTheory.Iso.hom_inv_id, CategoryTheory.Category.id_comp]
        _ = (bb ≫ e.hom) ≫ (e.inv ≫ R.toBase) := by
          rw [Category.assoc, Category.assoc]
    exact (cancel_mono e.hom).mp h2
  have hpdiag : @StackInGroupoids.Hom.IsFiberwiseEquiv (twoFibreProductStack r.left r.left)
      W.W.toStack (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} r.left r.left) := by
    refine (StackInGroupoids.Hom.isFiberwiseEquiv_iff _).mpr fun T => ?_
    rw [TauCeti.Stack.twoFiberProduct.snd_app_toFunctor]
    refine { essSurj := ⟨fun y => ⟨⟨y, y, Iso.refl _⟩, ⟨Iso.refl _⟩⟩⟩,
             full := ⟨fun {x x'} φ => by
               obtain ⟨a1, ha1⟩ := (hff T).2.map_surjective
                 (x.iso.hom ≫ ((r.left.app ⟨op T⟩).toFunctor.map φ) ≫ x'.iso.inv)
               have hw : (r.left.app ⟨op T⟩).toFunctor.map a1 ≫ x'.iso.hom =
                   x.iso.hom ≫ (r.left.app ⟨op T⟩).toFunctor.map φ := by
                 rw [ha1, Category.assoc]
                 congr 1
                 exact (Category.assoc _ _ _).trans
                   ((congrArg _ (CategoryTheory.Iso.inv_hom_id x'.iso)).trans
                     (CategoryTheory.Category.comp_id _))
               exact ⟨⟨a1, φ, hw⟩, rfl⟩⟩,
             faithful := ⟨fun {x x'} {aa bb} hh => by
               have hs : aa.snd = bb.snd := hh
               refine CategoryTheory.Limits.CategoricalPullback.hom_ext ?_ hs
               apply (hff T).1.map_injective
               apply (cancel_mono x'.iso.hom).mp
               rw [aa.w, bb.w, hs]⟩ }
  have hp' := coarseChart_projection_equivalence r.left r.left hv hpdiag a.2.1.left ebar
    hebar i hi jbarO hsub
  have hiso : IsIso (Limits.pullback.snd c.left.hom jbarO) :=
    coarsePullback_iso_of_projection_equivalence ⟨hbDM, hbSep, hbFT⟩ ⟨haDM, haSep, haFT⟩ r
      b.2.1 a.2.1 hbCoarse haCoarse c
      (isoOfStrongTransModification
        (fun s => inferInstanceAs (IsGroupoid ↥(((StackOver.ofAlgSpace a.1).X.toSchPseudofunctor).obj s))) m)
      jbarO hjO hp'
  let l : yoneda.obj O.toScheme ⟶ b.1.left.obj :=
    inv (Limits.pullback.snd c.left.hom jbarO) ≫ Limits.pullback.fst c.left.hom jbarO
  have hl : l ≫ c.left.hom = jbarO := by
    simp only [l, Category.assoc, Limits.pullback.condition, IsIso.inv_hom_id_assoc]
  have hpb : IsPullback l (𝟙 _) c.left.hom jbarO :=
    IsPullback.of_iso_pullback ⟨by rw [hl, Category.id_comp]⟩
      (asIso (Limits.pullback.snd c.left.hom jbarO)).symm rfl (IsIso.inv_hom_id _)
  have hlo : (@IsOpenImmersion).presheaf l :=
    (MorphismProperty.relative_isStableUnderBaseChange
      (F := yoneda) (P := @IsOpenImmersion.{u})).of_isPullback hpb.flip hjO
  have hldense : DenseRange (Points.map l) :=
    (presheafOpen_range_isOpen l hlo).dense
      ⟨Points.map l (schemePoint O.toScheme (Classical.choice hU)), schemePoint O.toScheme _, rfl⟩
  exact ⟨O.toScheme, O.ι, inferInstance, hU, l, hlo, hldense, hl⟩

end HodgeAtoms.Stack
