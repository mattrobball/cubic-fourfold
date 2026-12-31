module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.cycle_pushforward

import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.induced_coarse_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.coarse_map_proper
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.coarse_map_point_homeomorphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.homeomorphic_cycle_pushforward_generators
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.coarse_moduli_pushforward_injective.coarse_square_proper
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- For a coarse moduli space `(M, π)` of a separated finite-type Deligne–Mumford stack `Z` over a
field `K`, `M` is Deligne–Mumford, `π` is proper, `π_*` is injective on rational `k`-cycles for
every `k`, and for any proper morphism `q : Z' ⟶ Z` from another separated finite-type DM stack
with coarse moduli space `(M', π')`, the universal property of `(M', π')` applied to `q ≫ π` yields
a proper morphism `g : M' ⟶ M` over `Spec K` that preserves density of the image on points. -/
@[blueprint "generically_finite_image.coarse_moduli_pushforward_injective"]
theorem coarseModuli_pushforward_injective {K : Type u} [Field K]
    {Z : StackOver (Spec (CommRingCat.of K))}
    (hZ : IsDeligneMumford Z.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack Z ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Z)
    (M : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
    (hMSep : dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M))
    (hMFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M))
    (π : StackOver.Hom Z (StackOver.ofAlgSpace M))
    (hCoarse : coarseModuliSpaceDMStack Z hZ.1 hZ.2.1 hZ.2.2 M.left π.left) :
    ∃ (hMDM : IsDeligneMumford (StackOver.ofAlgSpace M).X)
      (hπ : IsProperMorphismDMStacks hZ ⟨hMDM, hMSep, hMFT⟩ π),
      (∀ k : ℤ, Function.Injective (cyclePushforward hZ ⟨hMDM, hMSep, hMFT⟩ π hπ k)) ∧
      ∀ {Z' : StackOver (Spec (CommRingCat.of K))}
        (hZ' : IsDeligneMumford Z'.X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack Z' ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack Z')
        (M' : Over (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))))
        (hM' : IsDeligneMumford (StackOver.ofAlgSpace M').X ∧
          dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M') ∧
          dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M'))
        (π' : StackOver.Hom Z' (StackOver.ofAlgSpace M'))
        (_ : coarseModuliSpaceDMStack Z' hZ'.1 hZ'.2.1 hZ'.2.2 M'.left π'.left)
        (q : StackOver.Hom Z' Z)
        (_ : IsProperMorphismDMStacks hZ' hZ q),
        ∃ (g : M' ⟶ M)
          (gStack : StackOver.Hom (StackOver.ofAlgSpace M') (StackOver.ofAlgSpace M)),
          gStack.left = HodgeAtoms.Stack.ofPresheafHom g.left.hom ∧
          IsProperMorphismDMStacks hM' ⟨hMDM, hMSep, hMFT⟩ gStack ∧
          Nonempty (((show Z'.X.toSchPseudofunctor ⟶
              (StackOver.ofAlgSpace M').X.toSchPseudofunctor from π'.left) ≫ gStack.left) ≅
            (show Z'.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from q.left) ≫ π.left) ∧
          (@Dense (dmFiniteTypeProperStacks.points Z.X)
            (dmFiniteTypeProperStacks.pointsTopology Z.X)
            {y | ∃ a : StackFieldPoint Z'.X.toSchPseudofunctor,
              y = (show dmFiniteTypeProperStacks.points Z.X from
                Quot.mk _ ⟨a.S, a.isSpecOfField,
                  (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩)} →
            DenseRange (Points.map g.left.hom)) := by
  classical
  have hMDM : IsDeligneMumford (StackOver.ofAlgSpace M).X :=
    algebraicSpace_isDeligneMumford M.left
  let hM : IsDeligneMumford (StackOver.ofAlgSpace M).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.ofAlgSpace M) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.ofAlgSpace M) :=
    ⟨hMDM, hMSep, hMFT⟩
  have hπ := coarseMap_isProper hZ M hM π hCoarse
  obtain ⟨e, he⟩ := coarseMap_pointsHomeomorph hZ M π hCoarse
  refine ⟨hMDM, hπ, ?_, ?_⟩
  · intro k
    obtain ⟨v, c, hv, hc, hgen⟩ :=
      cyclePushforward_generators_of_pointsHomeomorph hZ M hM π hπ e he k
    let Target := {V : IntegralSubstack.IntegralClosedSubstack (StackOver.ofAlgSpace M) //
      V.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k}
    have hlin := (Finsupp.linearIndependent_single_one ℚ Target).comp v hv
    have hscaled := hlin.units_smul (fun w => Units.mk0 (c w) (hc w))
    have hind : LinearIndependent ℚ (fun w => Finsupp.single (v w) (c w)) := by
      change LinearIndependent ℚ
        (fun w => Units.mk0 (c w) (hc w) • Finsupp.single (v w) (1 : ℚ)) at hscaled
      simpa only [Units.smul_def, Units.val_mk0, Finsupp.smul_single, smul_eq_mul,
        mul_one] using hscaled
    have hmap : cyclePushforward hZ hM π hπ k =
        Finsupp.linearCombination ℚ (fun w => Finsupp.single (v w) (c w)) := by
      apply Finsupp.lhom_ext
      intro w r
      rw [show Finsupp.single w r = r • Finsupp.single w (1 : ℚ) by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]]
      simp only [map_smul, hgen w, Finsupp.linearCombination_single, one_smul]
    rw [hmap]
    exact hind.finsuppLinearCombination_injective
  · intro Z' hZ' M' hM' π' hCoarse' q hq
    obtain ⟨f, ⟨⟨m⟩, _⟩⟩ :=
      inducedCoarseMorphism Z' Z.X.toSchPseudofunctor hZ'.1 hZ'.2.1 hZ'.2.2
        M'.left M.left π'.left π.left hCoarse' q.left
    have hpt (T : Scheme.{u}) (x : Z'.X.toSchPseudofunctor.obj ⟨op T⟩) :
        f.hom.app (op T) (pt M'.left.obj ((π'.left.app ⟨op T⟩).toFunctor.obj x)) =
          pt M.left.obj ((π.left.app ⟨op T⟩).toFunctor.obj
            ((q.left.app ⟨op T⟩).toFunctor.obj x)) :=
      hom_eq M.left.obj ((m.app ⟨op T⟩).toNatTrans.app x)
    have hbase : f ≫ M.hom = M'.hom := by
      have huniq := hCoarse'.1 (AlgSpace.ofScheme.obj (Spec (CommRingCat.of K))) Z'.toBase
      have hleft : Nonempty (Pseudofunctor.StrongTrans.Modification
          (π'.left.vcomp
            (HodgeAtoms.Stack.ofPresheafHom (f ≫ M.hom).hom))
          Z'.toBase) := by
        have heq : π'.left.vcomp
            (HodgeAtoms.Stack.ofPresheafHom (f ≫ M.hom).hom) =
            Z'.toBase := by
          apply strongTrans_eq_of_pt
          intro T x
          exact (congrArg (M.hom.hom.app (op T)) (hpt T x)).trans
            ((π.str_app T ((q.left.app ⟨op T⟩).toFunctor.obj x)).trans (q.str_app T x))
        rw [heq]
        exact ⟨Pseudofunctor.StrongTrans.Modification.id _⟩
      have hright : Nonempty (Pseudofunctor.StrongTrans.Modification
          (π'.left.vcomp (HodgeAtoms.Stack.ofPresheafHom M'.hom.hom))
          Z'.toBase) := by
        have heq : π'.left.vcomp
            (HodgeAtoms.Stack.ofPresheafHom M'.hom.hom) =
            Z'.toBase := Over.w π'
        rw [heq]
        exact ⟨Pseudofunctor.StrongTrans.Modification.id _⟩
      exact huniq.unique hleft hright
    let g : M' ⟶ M := Over.homMk f hbase
    let gStack : StackOver.Hom (StackOver.ofAlgSpace M') (StackOver.ofAlgSpace M) :=
      StackOver.Hom.mk' (HodgeAtoms.Stack.ofPresheafHom f.hom) (by
        intro T x
        exact congrFun (congrArg (fun a => a.hom.app (op T)) hbase) (pt M'.left.obj x))
    have hcomm : (show Z'.X.toSchPseudofunctor ⟶
        (StackOver.ofAlgSpace M').X.toSchPseudofunctor from π'.left) ≫ gStack.left =
      (show Z'.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor from q.left) ≫ π.left := by
      apply strongTrans_eq_of_pt
      exact hpt
    refine ⟨g, gStack, rfl, coarseSquare_isProper hZ' hZ M' M hM' hM π' hCoarse' q hq
      π hπ gStack hcomm, ⟨eqToIso hcomm⟩, ?_⟩
    intro hdense
    let _ : TopologicalSpace (dmFiniteTypeProperStacks.points Z.X) :=
      dmFiniteTypeProperStacks.pointsTopology Z.X
    let S : Set (dmFiniteTypeProperStacks.points Z.X) :=
      {y | ∃ a : StackFieldPoint Z'.X.toSchPseudofunctor,
        y = Quot.mk _ ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩}
    change Dense S at hdense
    have himage : Dense (e '' S) := by
      rw [dense_iff_closure_eq, ← e.image_closure, hdense.closure_eq, Set.image_univ,
        e.surjective.range_eq]
    apply himage.mono
    rintro y ⟨_, ⟨a, rfl⟩, rfl⟩
    refine ⟨Points.mk ⟨a.S, a.isSpecOfField,
      pt M'.left.obj ((π'.left.app ⟨op a.S⟩).toFunctor.obj a.x)⟩, ?_⟩
    rw [he ⟨a.S, a.isSpecOfField, (q.left.app ⟨op a.S⟩).toFunctor.obj a.x⟩, Points.map_mk]
    exact congrArg
      (fun x => (Points.mk ⟨a.S, a.isSpecOfField, x⟩ : Points M.left.obj)) (hpt a.S a.x)

end HodgeAtoms.Stack
