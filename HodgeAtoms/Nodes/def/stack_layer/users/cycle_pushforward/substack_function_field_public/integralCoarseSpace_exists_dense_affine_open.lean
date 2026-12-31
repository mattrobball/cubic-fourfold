module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open.decent_algspace_nonempty_open_scheme
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.closed_substack_over
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.coarse_moduli_space_dm_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack_public.IntegralClosedSubstack
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
import Mathlib.CategoryTheory.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Subcategory

/-!
# The function field of an integral closed substack

New-layer restatement (stacks over a base scheme `S`, any universe `u`; algebraic spaces are
TauCeti's `AlgSpace`) of the old file `…/cycle_pushforward/substack_function_field.lean` (stated
there over `Spec ℂ` at universe 0). Nothing here uses the complex numbers. The coarse space is
chosen from `coarseModuliSpace_exists` over a separated Noetherian base. The old `ℂ`-algebra
isomorphism of function fields becomes a ring isomorphism, determined by its compatibility with the
two open immersions.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory


/-- Let `W` be an integral closed substack of a stack `X` over `B`, and `M` an algebraic space that
is a coarse moduli space of `W` (for some morphism `W ⟶ M` and some witnesses that `W` is
Deligne--Mumford, separated and of finite type over `B`). If `M` is integral, there are a
nonempty integral affine scheme `V` and a representable open immersion `h_V ⟶ M` whose map on
points `|V| → |M|` has dense range. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.dense_affine_open"]
theorem integralCoarseSpace_exists_dense_affine_open {B : Scheme.{u}} (X : StackOver B)
    (W : IntegralClosedSubstack X) (M : AlgSpace.{u})
    (hCoarse :
      ∃ (hDM : IsDeligneMumford W.W.toStack)
        (hSep : dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver X))
        (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver X))
        (π_W : StackInGroupoids.Hom W.W.toStack (ofAlgSpace M)),
        coarseModuliSpaceDMStack (W.W.toStackOver X) hDM hSep hFT M π_W)
    (hIntegral : integralAlgebraicSpace M) :
    ∃ V : Scheme.{u}, IsAffine V ∧ Nonempty V ∧ IsIntegral V ∧
      ∃ j : yoneda.obj V ⟶ M.obj,
        (@IsOpenImmersion).presheaf j ∧ DenseRange (Points.map j) := by
  have ⟨hDecent, hRed, hIrr⟩ := hIntegral
  obtain ⟨U, a, hU_ne, ha, hEmb⟩ :=
    decentAlgSpace_exists_nonempty_openScheme hDecent hIrr.toNonempty
  obtain ⟨u₀⟩ := hU_ne
  obtain ⟨W, hW, hu₀W⟩ : ∃ W : U.Opens, IsAffineOpen W ∧ u₀ ∈ W := by
    obtain ⟨_, ⟨W, hW, rfl⟩, hu₀W, -⟩ :=
      U.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ u₀) isOpen_univ
    exact ⟨W, hW, hu₀W⟩
  let V : Scheme.{u} := W.toScheme
  have hV_aff : IsAffine V := hW
  have hV_ne : Nonempty V := ⟨⟨u₀, hu₀W⟩⟩
  let j : yoneda.obj V ⟶ M.obj := yoneda.map W.ι ≫ a
  have hj : (@IsOpenImmersion).presheaf j := by
    have : MorphismProperty.IsStableUnderComposition @IsOpenImmersion.{u} :=
      MorphismProperty.IsMultiplicative.toIsStableUnderComposition
    have hcomp : (MorphismProperty.presheaf @IsOpenImmersion.{u}).IsStableUnderComposition :=
      MorphismProperty.relative_isStableUnderComposition (F := yoneda) (P := @IsOpenImmersion.{u})
    exact MorphismProperty.comp_mem _ _ _
      (MorphismProperty.relative_map (F := yoneda) (P := @IsOpenImmersion.{u})
        (inferInstance : IsOpenImmersion W.ι)) ha
  have hV_preirr : PreirreducibleSpace V := by
    have hf : Topology.IsOpenEmbedding (fun v : V => Points.map a (schemePoint U (W.ι v))) :=
      hEmb.comp W.ι.isOpenEmbedding
    refine ⟨?_⟩
    intro s t hs ht hne_s hne_t
    obtain ⟨y, -, ⟨v₁, hv₁, rfl⟩, ⟨v₂, hv₂, h2⟩⟩ :=
      hIrr.isPreirreducible_univ
        ((fun v : V => Points.map a (schemePoint U (W.ι v))) '' s)
        ((fun v : V => Points.map a (schemePoint U (W.ι v))) '' t)
        (hf.isOpenMap s hs) (hf.isOpenMap t ht)
        (by simpa using hne_s.image (fun v : V => Points.map a (schemePoint U (W.ι v))))
        (by simpa using hne_t.image (fun v : V => Points.map a (schemePoint U (W.ι v))))
    exact ⟨v₁, trivial, hv₁, hf.injective h2.symm ▸ hv₂⟩
  have hV_irr : IrreducibleSpace V := @IrreducibleSpace.mk _ _ hV_preirr hV_ne
  have hV_red : IsReduced V := by
    obtain ⟨X₀, b, hb⟩ := M.property.exists_etaleAtlas
    have : IsReduced X₀ := hRed ⟨X₀, b, hb⟩
    let P := hb.relativelyRepresentable.pullback j
    let qV : P ⟶ V := hb.relativelyRepresentable.snd j
    let qX : P ⟶ X₀ := hb.relativelyRepresentable.fst' j
    have : Etale qV := hb.etale.property_snd j
    have : Surjective qV := hb.surjective_snd j
    let eYon : yoneda.obj P ≅ yoneda.obj (hj.rep.pullback b) :=
      (hb.relativelyRepresentable.isPullback j).isoIsPullback _ _ (hj.rep.isPullback b).flip
    let hP_iso : P ≅ hj.rep.pullback b := yoneda.preimageIso eYon
    have hqX_eq : qX = hP_iso.hom ≫ hj.rep.snd b := by
      apply yoneda.map_injective
      rw [Functor.map_comp, show yoneda.map hP_iso.hom = eYon.hom from yoneda.map_preimage eYon.hom]
      simp [eYon, qX, hb.relativelyRepresentable.map_fst' j]
    have : IsOpenImmersion (hj.rep.snd b) := hj.property_snd b
    have : IsOpenImmersion qX := hqX_eq ▸ inferInstance
    have : IsReduced P := isReduced_of_isOpenImmersion qX
    have (v : V) : _root_.IsReduced (V.presheaf.stalk v) := by
      obtain ⟨p, hp⟩ := (‹Surjective qV›).surj v
      subst hp
      algebraize [(qV.stalkMap p).hom]
      have hff : (qV.stalkMap p).hom.FaithfullyFlat :=
        @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
          (Flat.stalkMap qV p) (qV.toLRSHom.prop p)
      exact isReduced_of_injective (qV.stalkMap p).hom hff.injective
    exact isReduced_of_isReduced_stalk V
  have hV_int : IsIntegral V := isIntegral_of_irreducibleSpace_of_isReduced V
  refine ⟨V, hV_aff, hV_ne, hV_int, j, hj, ?_⟩
  have hFieldSub : ∀ {S : Scheme.{u}}, IsSpecOfField S → Subsingleton S ∧ Nonempty S := by
    intro S hS
    obtain ⟨K, hK, ⟨e⟩⟩ := hS
    let _ := hK.toField
    let e : S ≅ Spec (CommRingCat.of K) := e
    refine ⟨⟨fun x y => ?_⟩, ⟨e.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e x, ← Scheme.hom_inv_apply e y,
      Subsingleton.elim (e.hom x) (e.hom y)]
  have hRelTrans : ∀ {a b c : FieldPoint M.obj},
      (∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (k : L ⟶ b.S),
        M.obj.map i.op a.x = M.obj.map k.op b.x) →
      (∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ b.S) (k : L ⟶ c.S),
        M.obj.map i.op b.x = M.obj.map k.op c.x) →
      ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (k : L ⟶ c.S),
        M.obj.map i.op a.x = M.obj.map k.op c.x := by
    rintro a b c ⟨L1, hL1, i1, j1, e1⟩ ⟨L2, hL2, i2, j2, e2⟩
    let pt1 : L1 := Classical.choice (hFieldSub hL1).2
    let pt2 : L2 := Classical.choice (hFieldSub hL2).2
    have hpt : j1 pt1 = i2 pt2 := @Subsingleton.elim _ (hFieldSub b.isSpecOfField).1 _ _
    obtain ⟨z, -, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := j1) (g := i2) pt1 pt2 hpt
    let Q := Limits.pullback j1 i2
    let t1 : Spec (Q.residueField z) ⟶ L1 := Q.fromSpecResidueField z ≫ Limits.pullback.fst j1 i2
    let s1 : Spec (Q.residueField z) ⟶ L2 := Q.fromSpecResidueField z ≫ Limits.pullback.snd j1 i2
    have hcomp : t1 ≫ j1 = s1 ≫ i2 := by
      simp [t1, s1, Category.assoc, Limits.pullback.condition]
    refine ⟨Spec (Q.residueField z), ⟨Q.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      t1 ≫ i1, s1 ≫ j2, ?_⟩
    calc M.obj.map (t1 ≫ i1).op a.x
        = M.obj.map t1.op (M.obj.map i1.op a.x) := by simp [op_comp, Functor.map_comp]
      _ = M.obj.map t1.op (M.obj.map j1.op b.x) := by rw [e1]
      _ = M.obj.map (t1 ≫ j1).op b.x := by simp [op_comp, Functor.map_comp]
      _ = M.obj.map (s1 ≫ i2).op b.x := by rw [hcomp]
      _ = M.obj.map s1.op (M.obj.map i2.op b.x) := by simp [op_comp, Functor.map_comp]
      _ = M.obj.map s1.op (M.obj.map j2.op c.x) := by rw [e2]
      _ = M.obj.map (s1 ≫ j2).op c.x := by simp [op_comp, Functor.map_comp]
  have hMkEq : ∀ {a b : FieldPoint M.obj},
      (Points.mk a : Points M.obj) = Points.mk b →
        ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (k : L ⟶ b.S),
          M.obj.map i.op a.x = M.obj.map k.op b.x := by
    intro a b h
    have hEq : Equivalence (fun a b : FieldPoint M.obj =>
        ∃ (L : Scheme.{u}) (_ : IsSpecOfField L) (i : L ⟶ a.S) (k : L ⟶ b.S),
          M.obj.map i.op a.x = M.obj.map k.op b.x) :=
      { refl := fun a => ⟨a.S, a.isSpecOfField, 𝟙 a.S, 𝟙 a.S, rfl⟩
        symm := fun {a b} ⟨L, hL, i, k, e⟩ => ⟨L, hL, k, i, e.symm⟩
        trans := hRelTrans }
    exact hEq.eqvGen_iff.mp (Points.eqvGen_of_mk_eq h)
  have hSchemeMap : ∀ {A B : Scheme.{u}} (v : A ⟶ B) (z : A),
      Points.map (yoneda.map v) (schemePoint A z) = schemePoint B (v z) := by
    intro A B v z
    simp only [schemePoint, Points.map_mk]
    refine Points.sound ⟨Spec (A.residueField z), ⟨A.residueField z, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, Spec.map (v.residueFieldMap z), ?_⟩
    simp only [yoneda_obj_map, yoneda_map_app, op_id, unop_id, Quiver.Hom.unop_op,
      Category.id_comp]
    exact (Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField v z).symm
  have hOpen : IsOpen (Set.range (Points.map j)) := by
    rw [isOpen_iSup_iff]
    intro T
    rw [isOpen_iSup_iff]
    intro u
    rw [isOpen_coinduced]
    have hpre : (fun y : T => Points.map u (schemePoint T y)) ⁻¹' Set.range (Points.map j) =
        Set.range (hj.rep.snd u) := by
      ext y
      constructor
      · rintro ⟨q, hq⟩
        revert hq
        refine Points.ind ?_ q
        intro a hq
        let xy : Spec (T.residueField y) ⟶ T := T.fromSpecResidueField y
        obtain ⟨L, hL, i, k, he⟩ := hMkEq (a := ⟨a.S, a.isSpecOfField, j.app _ a.x⟩)
          (b := ⟨Spec (T.residueField y), ⟨T.residueField y, Field.toIsField _, ⟨Iso.refl _⟩⟩,
            u.app _ xy⟩) (by simpa only [schemePoint, Points.map_mk, xy] using hq)
        have hEq : j.app (op L) (i ≫ a.x) = u.app (op L) (k ≫ xy) := by
          calc j.app (op L) (i ≫ a.x)
              = j.app (op L) ((yoneda.obj V).map i.op a.x) := by simp
            _ = M.obj.map i.op (j.app (op a.S) a.x) := by simpa using (j.naturality_apply i.op a.x)
            _ = M.obj.map k.op (u.app _ xy) := he
            _ = u.app (op L) ((yoneda.obj T).map k.op xy) := by
                simpa using (u.naturality_apply k.op xy).symm
            _ = u.app (op L) (k ≫ xy) := by simp
        have hnat : yoneda.map (i ≫ a.x) ≫ j = yoneda.map (k ≫ xy) ≫ u := by
          apply yonedaEquiv.injective
          rw [yonedaEquiv_comp, yonedaEquiv_comp, yonedaEquiv_yoneda_map, yonedaEquiv_yoneda_map]
          exact hEq
        let ℓ : L ⟶ hj.rep.pullback u := hj.rep.lift' (i ≫ a.x) (k ≫ xy) hnat
        let pL : L := Classical.choice (hFieldSub hL).2
        refine ⟨ℓ pL, ?_⟩
        rw [← Scheme.Hom.comp_apply ℓ (hj.rep.snd u), hj.rep.lift'_snd (i ≫ a.x) (k ≫ xy) hnat,
          Scheme.Hom.comp_apply]
        exact Scheme.fromSpecResidueField_apply y (k pL)
      · rintro ⟨z, rfl⟩
        refine ⟨Points.map (yoneda.map (hj.rep.fst' u)) (schemePoint (hj.rep.pullback u) z), ?_⟩
        have hw : yoneda.map (hj.rep.fst' u) ≫ j = yoneda.map (hj.rep.snd u) ≫ u := by
          simpa [hj.rep.map_fst' u] using hj.rep.w u
        rw [← pointsMap_comp, hw, pointsMap_comp, hSchemeMap]
    rw [hpre]
    have hopenSnd : IsOpenImmersion (hj.rep.snd u) := hj.property_snd u
    exact hopenSnd.isOpen_range
  have hRangeNe : (Set.range (Points.map j)).Nonempty := by
    obtain ⟨v⟩ := hV_ne
    exact ⟨Points.map j (schemePoint V v), ⟨schemePoint V v, rfl⟩⟩
  rw [DenseRange, dense_iff_inter_open]
  intro O hO hOne
  obtain ⟨x, -, hxO, hxj⟩ := hIntegral.2.2.isPreirreducible_univ O (Set.range (Points.map j))
    hO hOpen (by simpa using hOne) (by simpa using hRangeNe)
  exact ⟨x, hxO, hxj⟩






section CoarsePairGerm



end CoarsePairGerm




/- The pointwise range statement is separated as a child: it is the stack-to-coarse-space
   compatibility needed before applying the open immersion argument below. -/


end HodgeAtoms.Stack
