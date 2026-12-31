module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
public import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.SchematicDensity
public import TauCeti.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.rigid_atlas.rigid_chart_represents.module_pullback_transport
import StacksFrontier.AlgebraicGeometry.Spaces.EffectiveCartierEtaleEquiv.IdealDescent

public section
open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- The open obtained by removing a smooth attaching section is schematically
dense after every base change, even a nonflat one. -/
theorem bigJFixed_cut_density {X S T D : Scheme.{0}} (p : X ⟶ S) [PrestableFamily p]
    (s : S ⟶ X) (hs : s ≫ p = 𝟙 S) (hm : Set.range s ⊆ p.smoothLocus)
    (e : D ⟶ X) [IsOpenImmersion e] (he : Set.range e = (Set.range s)ᶜ)
    (g : T ⟶ S) : IsSchemeTheoreticallyDominant (pullback.fst (pullback.fst p g) e) := by
  have : IsClosedImmersion s := s.isClosedImmersion_of_comp_eq_id hs
  have h := Scheme.Hom.isRelativeEffectiveCartier_ker_of_comp_eq_id s hs p.smoothLocus hm
  let I := s.ker.comap (pullback.fst p g)
  have : IsSchemeTheoreticallyDominant (Scheme.Opens.ι I.support.compl) :=
    (h.comap g).isEffectiveCartier.isSchemeTheoreticallyDominant_support_compl_ι
  have eq : Set.range (pullback.fst (pullback.fst p g) e) = Set.range (Scheme.Opens.ι I.support.compl) := by
    rw [Scheme.Pullback.range_fst_of_isPullback (IsPullback.of_hasPullback _ e),
      Scheme.Opens.range_ι,he]
    change _ = (I.support : Set ↥(pullback p g : Scheme))ᶜ
    unfold I
    rw [Scheme.IdealSheafData.support_comap,TopologicalSpace.Closeds.coe_preimage,
      Scheme.Hom.support_ker,(IsClosedImmersion.isClosedEmbedding s).isClosed_range.closure_eq]
    rfl
  rw [isSchemeTheoreticallyDominant_iff,← IsOpenImmersion.isoOfRangeEq_hom_fac _ _ eq,
    Scheme.Hom.ker_comp_of_isIso,Scheme.Hom.ker_eq_bot]

/-- After base change, the closed piece is still exactly the schematic closure
of the pulled-back labelled open. -/
theorem bigJFixed_cut_lift {X C S T D : Scheme.{0}} (π : C ⟶ S) (i : X ⟶ C)
    [IsClosedImmersion i] [PrestableFamily (i ≫ π)] (s : S ⟶ X)
    (hs : s ≫ i ≫ π = 𝟙 S) (hm : Set.range s ⊆ (i ≫ π).smoothLocus)
    (e : D ⟶ X) [IsOpenImmersion e] (he : Set.range e = (Set.range s)ᶜ)
    [IsOpenImmersion (e ≫ i)] (g : T ⟶ S) :
    (pullback.fst (pullback.fst π g) (e ≫ i)).ker = i.ker.comap (pullback.fst π g) := by
  have b := (IsPullback.of_hasPullback (i ≫ π) g).flip.of_right'
    (IsPullback.of_hasPullback π g).flip
  have d := bigJFixed_cut_density (i ≫ π) s hs hm e he g
  have a := (IsPullback.of_hasPullback (pullback.fst (i ≫ π) g) e).paste_horiz b
  have eq := a.isoPullback_hom_fst
  rw [← Stacks.Divisors.ker_eq_comap_of_isPullback b,← Scheme.Hom.ker_comp_of_isSchemeTheoreticallyDominant
    (pullback.fst (pullback.fst (i ≫ π) g) e),← eq,Scheme.Hom.ker_comp_of_isIso]

/-- A labelled cut on the base change is uniquely cartesian as soon as its
punctured open is the inverse image of the original labelled open. -/
theorem bigJFixed_cut_descent {X C S T D Z : Scheme.{0}} (π : C ⟶ S) (i : X ⟶ C)
    [IsClosedImmersion i] [PrestableFamily (i ≫ π)] (s : S ⟶ X)
    (hs : s ≫ i ≫ π = 𝟙 S) (hm : Set.range s ⊆ (i ≫ π).smoothLocus)
    (e : D ⟶ X) [IsOpenImmersion e] (he : Set.range e = (Set.range s)ᶜ)
    [IsOpenImmersion (e ≫ i)] (g : T ⟶ S)
    (j : Z ⟶ pullback π g) [IsClosedImmersion j] (U : (pullback π g).Opens)
    (hj : j.ker = U.ι.ker) (hu : (U : Set ↥(pullback π g : Scheme)) = pullback.fst π g ⁻¹' Set.range (e ≫ i)) :
    ∃! b : Z ⟶ X, IsPullback j b (pullback.fst π g) i := by
  have eq : Set.range U.ι = Set.range (pullback.fst (pullback.fst π g) (e ≫ i)) := by
    rw [U.range_ι,hu,Scheme.Pullback.range_fst_of_isPullback (IsPullback.of_hasPullback _ _)]
  have ker : j.ker = i.ker.comap (pullback.fst π g) := by
    rw [hj,← IsOpenImmersion.isoOfRangeEq_hom_fac _ _ eq,Scheme.Hom.ker_comp_of_isIso]
    exact bigJFixed_cut_lift π i s hs hm e he g
  obtain ⟨b,pb⟩ := Stack.exists_isPullback_of_ker_eq_comap j _ i ker
  exact ⟨b,pb,fun k hk => (cancel_mono i).mp (hk.w.symm.trans pb.w)⟩

end HodgeAtoms
