module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.interface_cut
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.stationary_family
import HodgeAtoms.Nodes.«def».stack_layer.users.stable_maps.«stability_iff_finite_automorphisms.glue_total_aut»
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_reduction_existence.tame_nodal_domination.sections
import Mathlib.Analysis.Complex.Polynomial.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.smooth_cut
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.singular_section
import HodgeAtoms.Nodes.«def».stack_layer.genus_zero.pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.mark_smooth_collision
import TauCeti.AlgebraicGeometry.Noetherian

public section
open CategoryTheory AlgebraicGeometry Limits Opposite HodgeAtoms.Stack
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped MonObj
open TauCeti TauCeti.NodeAlgebra IsLocalRing
namespace HodgeAtoms
local notation "S" => Spec (CommRingCat.of ℂ)
set_option quotPrecheck false in
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift.{0} (Fin 1))

set_option backward.isDefEq.respectTransparency false in
/-- A moving and a stationary normalized component meeting at a node
of a stable complex fibre give a smooth local cut of the marked family. -/
theorem bigJFixed_family_cut (Y : Over S) [IsSeparated Y.hom] [ModObj (T).X Y]
    {R : Type} [CommRing R] [IsNoetherianRing R] (base : Spec (.of R) ⟶ S)
    {n : ℕ} (F : MarkedMapObject Y.hom base n) (r : Over.mk (𝟙 S) ⟶ Over.mk base) :
    let A := TargetPresheafAction.ofModObj T Y
    let ξ := (markedMapPull Y.hom n r).obj F
    let C := ξ.of.obj.curve
    let π := F.of.obj.curve.toBase
    let p := pullback.fst π r.left
    ξ.of.obj.IsStableMap →
    (∀ l : Over.mk (𝟙 S) ⟶ (T).X, IsOfFinOrder l →
      ∃ e : F.of.obj.curve ≅ F.of.obj.curve,
        e.hom.hom ≫ F.of.obj.map = F.of.obj.map ≫
          (A.act (Over.mk base) (SemiCartesianMonoidalCategory.toUnit _ ≫ l)).hom) →
    ∀ {E D : Set C.total} (hE : E ∈ irreducibleComponents C.total)
      (hD : D ∈ irreducibleComponents C.total),
    let ν := (C.total.fromSpecResidueField hE.1.genericPoint).fromNormalization
    let j := (C.total.fromSpecResidueField hD.1.genericPoint).fromNormalization
    let Q := Over.mk (j ≫ C.toBase)
    let B := Over.mk (ν ≫ C.toBase)
    ∀ [IsIntegral Q.left] [Smooth Q.hom] [IsSeparated Q.hom]
      [IsIntegral B.left] [Nontrivial B.left] [Smooth B.hom] [IsSeparated B.hom]
      (s : S ⟶ Q.left) (_ : s ≫ Q.hom = 𝟙 _) (t : S ⟶ B.left) (_ : t ≫ B.hom = 𝟙 _),
    s ≫ j = t ≫ ν → (s ≫ j) (closedPoint ℂ) ∉ C.toBase.smoothLocus →
    (∀ l : Over.mk (𝟙 S) ⟶ (T).X, IsOfFinOrder l →
      ν ≫ ξ.of.obj.map ≫ (A.act (Over.mk (𝟙 S)) l).hom = ν ≫ ξ.of.obj.map) →
    ∀ f : Q ⟶ Y, j ≫ ξ.of.obj.map ≫ pullback.fst _ _ = f.left →
      f ∉ (fixedPointFunctor (T).X Y).obj (op Q) →
    let b := j ≫ p
    ∃ (L : Type) (_ : CommRing L) (_ : IsNoetherianRing L) (_ : ConnectedSpace (Spec (.of L)))
      (v : Spec (.of L) ⟶ Spec (.of R)), Smooth v ∧
      ∃ (Z : Scheme.{0}) (p : Z ⟶ F.of.obj.curve.total) (q : Z ⟶ Spec (.of L))
        (t : Spec (.of L) ⟶ Z) (U : Fin 2 → Z.Opens),
        IsPullback p q π v ∧
        (s ≫ b) (closedPoint ℂ) ∈ Set.range (t ≫ p) ∧ t ≫ q = 𝟙 _ ∧
        (∀ w, QuasiCompact (U w).ι) ∧ Disjoint (U 0 : Set Z) (U 1) ∧
        (U 0 : Set Z) ∪ U 1 = (Set.range t)ᶜ ∧
        let X := fun w => (U w).ι.ker.subscheme
        let i := fun w => (U w).ι.ker.subschemeι
        ∃ l : ∀ w, Spec (.of L) ⟶ X w, (∀ w, l w ≫ i w = t) ∧
          IsPullback (l 0) (l 1) (i 0) (i 1) ∧ IsPushout (l 0) (l 1) (i 0) (i 1) ∧
          ∀ w, ∃ _ : PrestableFamily (i w ≫ q), Stack.GenusZero (i w ≫ q) ∧
            Set.range (l w) ⊆ (i w ≫ q).smoothLocus ∧
            (∃ e : (U w).toScheme ⟶ X w, IsOpenImmersion e ∧ e ≫ i w = (U w).ι ∧
              Set.range e = (Set.range (l w))ᶜ) ∧
            ∀ {H : Scheme.{0}} (g : H ⟶ Spec (.of L)),
              (pullback.fst (pullback.fst q g) (U w).ι).ker = (i w).ker.comap (pullback.fst q g) := by
  intro A ξ C π p hs lift E D hE hD ν j Q B _ _ _ _ _ _ _ s hq t ht meet sing fixed f hf hm b
  have : Mono j := mono_markedMap_fromNormalization Y.hom (𝟙 S) n ξ hD
  have : Mono ν := mono_markedMap_fromNormalization Y.hom (𝟙 S) n ξ hE
  have : Mono r.left := ⟨by
    intro X a b h
    have eq : r.left ≫ base = 𝟙 S := Over.w r
    have he := congrArg (· ≫ base) h
    erw [Category.assoc,Category.assoc,eq,Category.comp_id,Category.comp_id] at he
    exact he⟩
  have : Mono p := inferInstanceAs (Mono (pullback.fst π r.left))
  obtain ⟨g,hg,test⟩ := bigJFixed_interface_cut Y ξ hs Q j rfl f hf B t ht hm
  obtain ⟨σ,ψ,hψ,hp,hν,all⟩ := bigJFixed_stationary_family Y (Over.mk base) F r hs lift hE fixed g hg
  obtain ⟨e,he⟩ := all D hD
  have ej : e.hom ≫ j = j ≫ ψ.hom.hom := he
  have se : s ≫ e.hom = s := by
    apply (cancel_mono j).mp
    rw [Category.assoc,ej,← Category.assoc,meet,Category.assoc,hν]
  have baseEq : p ≫ π = C.toBase ≫ r.left := pullback.condition
  have : Mono b := inferInstanceAs (Mono (j ≫ p))
  have : Mono (ν ≫ p) := by infer_instance
  refine test ψ hψ e.hom ej s hq se base r.left (Over.w r) π F.of.property b (ν ≫ p)
    ?_ ?_ (asIso σ.hom.hom) σ.hom.hom_comp_toBase ?_ ?_ ?_ ?_
  · dsimp only [b]
    rw [Category.assoc,baseEq,← Category.assoc]; rfl
  · rw [Category.assoc,baseEq,← Category.assoc]; rfl
  · change e.hom ≫ j ≫ p = (j ≫ p) ≫ σ.hom.hom
    erw [← Category.assoc,ej,Category.assoc,hp,Category.assoc]
  · change (ν ≫ p) ≫ σ.hom.hom = _
    erw [Category.assoc,← hp,← Category.assoc,hν]
  · dsimp only [b]
    rw [← Category.assoc,meet,Category.assoc]
  · intro hh
    apply sing
    apply Stack.preimage_smoothLocus_le_smoothLocus_of_isPullback (IsPullback.of_hasPullback π r.left)
    exact hh
end HodgeAtoms
