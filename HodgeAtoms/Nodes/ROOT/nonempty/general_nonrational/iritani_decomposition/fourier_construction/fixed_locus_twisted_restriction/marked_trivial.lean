module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.quotient_weight
public import HodgeAtoms.Nodes.Concepts.stable_map_quotient_marked_line_public.IsStableMapQuotientMarkedLine.api
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.pullback_trans
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback.api

public section
open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory

namespace HodgeAtoms
universe u
local notation "M" => Pseudofunctor.CoGrothendieck.map

set_option backward.isDefEq.respectTransparency false in
/-- A vertical transition with scalar one fixes every section on the big site. -/
theorem bigJFixed_scalar_trivial {A : StackInGroupoids.{u}} (L : StackFiniteLocallyFreeModule A)
    {z : A.toSchPseudofunctor.CoGrothendieck} (a : z ⟶ z) (ha : a.base = 𝟙 z.base)
    (h : bigJFixed_scalar_action L a ha 1) : ∀ s, L.carrier.val.map a.op s = s := by
  unfold bigJFixed_scalar_action at h
  rw [Scheme.Modules.globalSectionsSmul_one,Category.comp_id] at h
  let e : L.carrier.val.obj (op z) ≅
      (SheafOfModules.evaluation z.base.ringCatSheaf (op ⊤)).obj (L.pullback z).obj :=
    (PresheafOfModules.evaluation _ (op (Over.mk (𝟙 z)))).mapIso (L.pullbackIso z) ≪≫
      (SheafOfModules.evaluation z.base.ringCatSheaf (op ⊤)).mapIso
        ((Scheme.Modules.pullbackId z.base).app (L.pullback z).obj)
  intro s
  have aux (f : z ⟶ z) (b : z.base ⟶ z.base) (hb : f.base = b) :
      e.hom (L.carrier.val.map f.op s) =
        ((bigJFixed_transition L f b hb).hom.app ⊤)
          ((Stacks.AlgebraicGeometry.pullbackGlobalSections b (L.pullback z).obj).hom
            (e.hom s)) := by
    subst b
    have hh := bigJFixed_transition_hom L f f.base rfl
    have hcongr : Scheme.Modules.pullbackCongr (rfl : f.base = f.base) = Iso.refl _ := by
      apply Iso.ext
      simp [Scheme.Modules.pullbackCongr]
    rw [hcongr, Iso.refl_hom, NatTrans.id_app, Category.id_comp] at hh
    rw [hh]
    exact stackFiniteLocallyFree_pullback_trans_compat L f s
  apply (ConcreteCategory.bijective_of_isIso e.hom).1
  rw [aux a _ ha,h,← aux (𝟙 z) (𝟙 z.base) rfl]
  change e.hom (L.carrier.val.map (𝟙 (op z)) s) = _
  rw [L.carrier.val.map_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Trivial action passes to a bundle at the image object if its pullback
is identified with the original bundle on the big site. -/
theorem bigJFixed_trivial_pull {A B : StackInGroupoids.{u}} (p : StackInGroupoids.Hom A B)
    (L : StackFiniteLocallyFreeModule A) (N : StackFiniteLocallyFreeModule B)
    (e : L.carrier ≅ (stackFiniteLocallyFree_pullback p N).carrier)
    {z : A.toSchPseudofunctor.CoGrothendieck} (a : z ⟶ z)
    (h : ∀ s, L.carrier.val.map a.op s = s) :
    ∀ t, N.carrier.val.map ((M p).map a).op t = t := by
  let P := stackFiniteLocallyFree_pullback p N
  suffices ∀ t, P.carrier.val.map a.op t = t by
    unfold P at this
    rw [stackFiniteLocallyFree_pullback_carrier_val] at this
    exact this
  intro t
  let i := (SheafOfModules.evaluation _ (op z)).mapIso e
  obtain ⟨s,rfl⟩ := (ConcreteCategory.bijective_of_isIso i.hom).2 t
  have eq := PresheafOfModules.naturality_apply e.hom.val a.op s
  rw [h] at eq
  exact eq.symm

open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Pseudofunctor.StrongTrans
variable (Y : SmoothProjectiveComplexVariety) (T : Grp (Over (Spec (CommRingCat.of ℂ))))
    (hT : IsSplitTorusOver T) [ModObj T.X Y.over] (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)

local notation "Htor" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
local notation "Moduli" => stableMapEquivariantChowStack Y T hT n β ρ
set_option quotPrecheck false in
local notation "MapQuotient" => stackActionQuotient Htor (Moduli).stack (Moduli).action

set_option backward.isDefEq.respectTransparency false in
/-- The descended marked line supplies a single comparison with the
curve stack under which all vertical arrows of scalar one fix sections. -/
theorem bigJFixed_marked_trivial (i : Fin n)
    (L : StackFiniteLocallyFreeModule (MapQuotient).X)
    (hL : IsStableMapQuotientMarkedLine Y T hT n β ρ i L) :
      let S := Spec (CommRingCat.of ℂ)
      letI := degreeStableMapProperty_isClosed Y n β
      let A := degreeStableMapCoherentAction Y T hT n β
      let B := prestableCurveStack n S
      let c := (stableMapLabelledCurveForgetting Y T hT n β).choose
      let P := stackActionQuotientSlicePresentation Htor (Moduli).stack (Moduli).action
      let abs := (Over.forget S).op.toPseudofunctor
      ∃ (hG : IsGroupoidValued (markedCurveStack.{0} n))
        (hS : (markedCurveStack.{0} n).IsStack Scheme.fppfTopology)
        (hB : (∀ U : (Over S)ᵒᵖ, IsGroupoid (B.obj ⟨U⟩)) ∧ B.IsStack (Scheme.fppfTopology.over S))
        (d : P.1 ⟶ B) (j : P.1 ⟶ abs.comp (MapQuotient).X.toSchPseudofunctor)
        (b : (MapQuotient).X.toSchPseudofunctor ⟶ markedCurveStack n)
        (curveLine : StackFiniteLocallyFreeModule (⟨markedCurveStack n, hG, hS⟩ : StackInGroupoids)),
        IsTorsorQuotientCoconeEvaluation ρ (Moduli).stack (⟨B, hB⟩ : FppfSliceStack S) A c d ∧
        IsSliceInclusion.{1, 0, 0, 1} P.1 j ∧ Nonempty (j ≫ abs.whiskerLeft b ≅ d) ∧
        IsPrestableMarkedCotangentRepresentation i hG hS curveLine ∧
          ∀ (z : (MapQuotient).X.toSchPseudofunctor.CoGrothendieck)
            (a : z ⟶ z) (ha : a.base = 𝟙 z.base), bigJFixed_scalar_action L a ha 1 →
              ∀ s, curveLine.carrier.val.map ((M b).map a).op s = s := by
  obtain ⟨hG,hS,hB,d,j,b,N,hd,hj,he,hN,⟨e⟩⟩ :=
    (isStableMapQuotientMarkedLine_iff Y T hT n β ρ i L).mp hL
  refine ⟨hG,hS,hB,d,j,b,N,hd,hj,he,hN,?_⟩
  intro z a ha h
  exact bigJFixed_trivial_pull (B := ⟨markedCurveStack n,hG,hS⟩) b L N e a
    (bigJFixed_scalar_trivial L a ha h)

end HodgeAtoms
