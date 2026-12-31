module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.vector_bundle_homotopy.two_fibre_product_snd_over
public import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
public import Mathlib.AlgebraicGeometry.Fiber
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.flat_pullback.has_flat_pullback_length
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reducedImageFactorization
public import HodgeAtoms.Nodes.«def».stack_layer.users.flat_pullback.native_flat_morphism_public.IsFlatMorphismDMStacks
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.has_coarse_degree
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order_public.genericStabilizerOrder
public import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.CategoryTheory.Abelian.Opposite
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
public import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.Data.Int.Interval
import HodgeAtoms.Nodes.Concepts.scheme_stack_pullback_pair
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.chow_quotient.finite_point_fiber_degree_base_change
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u


open Classical in
/-- Base change of the `A`-chart degree from the residue field at `a`
to the residue field at a fibre point `x` of `f` over `a`: the finite
point fibre degree of `rA` at the residue-field point of `x` read
through `f` is still `t`. Step of
`flatProperAtlasPullbackChartDegree`. -/
@[blueprint "stack_flat_proper_atlas_pullback_chart_degree_r_at_y"]
theorem flatProperAtlasPullbackChartDegreeRAtY     {K : Type u} [Field K]
    {X Y Y' : StackOver (Spec (CommRingCat.of K))}
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (hY : IsDeligneMumford Y.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y)
    (hY' : IsDeligneMumford Y'.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack Y' ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack Y')
    (p : StackOver.Hom X Y) (hp : IsProperMorphismDMStacks hX hY p)
    (g : StackOver.Hom Y' Y) (hg : IsFlatMorphismDMStacks g.left)
    (g' : StackOver.Hom (StackOver.twoFibreProduct p g) X)
    (hg'proj : g'.left = TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p.left g.left)
    (hg' : IsFlatMorphismDMStacks g'.left)
    (hX' : IsDeligneMumford (StackOver.twoFibreProduct p g).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (StackOver.twoFibreProduct p g) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (StackOver.twoFibreProduct p g))
    (hp' : IsProperMorphismDMStacks hX' hY' (StackOver.twoFibreProductSnd p g))
    (k l : ℤ)
    (W : {W : IntegralClosedSubstack X //
      W.dimension = WithBot.some (Int.toNat k : ℕ∞) ∧ 0 ≤ k})
    (T : {T : IntegralClosedSubstack Y' //
      T.dimension = WithBot.some (Int.toNat l : ℕ∞) ∧ 0 ≤ l})
    (V : IntegralClosedSubstack Y)
    (hT : IsInverseImageComponent g V T.1)
    (q : StackOver.Hom (W.1.W.toStackOver X) (V.W.toStackOver Y))
    (hqfac : Nonempty (((show W.1.W.toStack.toSchPseudofunctor ⟶
        V.W.toStack.toSchPseudofunctor from q.left) ≫
        (show V.W.toStack.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from
          (V.W.inclusionOver Y).left)) ≅
      ((show W.1.W.toStack.toSchPseudofunctor ⟶
        X.X.toSchPseudofunctor from
          (W.1.W.inclusionOver X).left) ≫
        (show X.X.toSchPseudofunctor ⟶ Y.X.toSchPseudofunctor from p.left))))
    (U_W U_V : Scheme.{u}) (h : U_W ⟶ U_V) (hf : IsFinite h) (hfl : Flat h)
    (e : ℕ)
    (aW : StackInGroupoids.Hom (schemeStack U_W) W.1.W.toStack)
    (aV : StackInGroupoids.Hom (schemeStack U_V) V.W.toStack)
    (hred : IsReduced U_W) (hint : IsIntegral U_V)
    (hgenV : ∀ η : U_V, η ∈ genericPoints U_V →
      IsSubstackGenericPointImage Y.X V.W
        (dmFiniteTypeProperStacks.pointOfScheme Y.X U_V
          (aV.vcomp (V.W.inclusionOver Y).left) η))
    (hgenW : ∀ η : U_W, η ∈ genericPoints U_W → h η ∈ genericPoints U_V →
      IsSubstackGenericPointImage X.X W.1.W
        (dmFiniteTypeProperStacks.pointOfScheme X.X U_W
          (aW.vcomp (W.1.W.inclusionOver X).left) η))
    (haV : IsRepresentableWith (HoldsViaSome @Etale) aV)
    (haW : IsRepresentableWith (HoldsViaSome @Etale) aW)
    (hcomm : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack U_W).toSchPseudofunctor)
        (G := V.W.toStack.toSchPseudofunctor))
      (aW.vcomp q.left)
      ((HodgeAtoms.schemeStackMap h).vcomp aV)))
    (hdegW : ∀ (F' : Type u) [Field F']
      (t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F'))) W.1.W.toStack),
      closure {StackPoints.ofScheme t (IsLocalRing.closedPoint F')} = Set.univ →
      finitePointFiberDegree aW t = e)
    (h0e : 0 < e)
    (H : Scheme.{u}) (aH : StackInGroupoids.Hom (schemeStack H) W.1.W.toStack)
    (ρ : U_W ⟶ H) (m : ℕ) (hm : 0 < m)
    (haH : IsRepresentableWith (HoldsViaSome @Etale) aH)
    (hdegH : ∀ (F' : Type u) [Field F']
      (uH : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of F'))) W.1.W.toStack),
      closure {StackPoints.ofScheme uH (IsLocalRing.closedPoint F')} = Set.univ →
      finitePointFiberDegree aH uH = m)
    (hρ : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := (schemeStack U_W).toSchPseudofunctor)
      (G := W.1.W.toStack.toSchPseudofunctor))
      aW ((HodgeAtoms.schemeStackMap ρ).vcomp aH)))
    (hfull : IsTwoCartesian (HodgeAtoms.schemeStackMap ρ) (HodgeAtoms.schemeStackMap h)
      (aH.vcomp q.left) aV) 
    (A : Scheme.{u}) (hAnoeth : IsLocallyNoetherian A) (a : A)
    (rA : StackInGroupoids.Hom (schemeStack A) Y'.X)
    (b : U_V) (φ : A ⟶ U_V) (t : ℕ)
    (pA : (schemeStack A).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} g.left (V.W.inclusionOver Y).left))
    (hpt : 0 < t)
    (hpA : IsRepresentableWith (HoldsViaSome @Etale) pA)
    (hrAiso : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack A).toSchPseudofunctor)
        (G := Y'.X.toSchPseudofunctor))
      rA (pA.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g.left
        (V.W.inclusionOver Y).left))))
    (haGen : a ∈ genericPoints A)
    (haUnique : ∀ a' : A, IsSubstackGenericPointImage Y'.X T.1.W
      (dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA a') → a' = a)
    (hbGen : b ∈ genericPoints U_V)
    (hφFlat : Flat φ)
    (hφa : φ a = b)
    (hrAcomp : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack A).toSchPseudofunctor)
        (G := Y.X.toSchPseudofunctor))
      (rA.vcomp g.left)
      ((HodgeAtoms.schemeStackMap φ).vcomp
        (aV.vcomp (V.W.inclusionOver Y).left))))
    (hTgenA : IsSubstackGenericPointImage Y'.X T.1.W
      (dmFiniteTypeProperStacks.pointOfScheme Y'.X A rA a))
    (hVgenb : IsSubstackGenericPointImage Y.X V.W
      (dmFiniteTypeProperStacks.pointOfScheme Y.X U_V
        (aV.vcomp (V.W.inclusionOver Y).left) b))
    (hdegt : finitePointFiberDegree rA
      ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA) = t)
    (C : Scheme.{u}) (hCnoeth : IsLocallyNoetherian C) (f : C ⟶ A)
    (hfFin : IsFinite f) (hfFlat : Flat f)
    (branch : f.fiber a →
      {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
        IsInverseImageComponent g' W.1 Z})
    (hF : Finite (f.fiber a))
    (rC : StackInGroupoids.Hom (schemeStack C) (StackOver.twoFibreProduct p g).X)
    (ψ : C ⟶ U_W)
    (pC : (schemeStack C).toSchPseudofunctor.StrongTrans
      (TauCeti.Stack.twoFiberProduct.{u + 1, u} g'.left (W.1.W.inclusionOver X).left))
    (hpC : IsRepresentableWith (HoldsViaSome @Etale) pC)
    (hrCiso : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C).toSchPseudofunctor)
        (G := (StackOver.twoFibreProduct p g).X.toSchPseudofunctor))
      rC (pC.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} g'.left
        (W.1.W.inclusionOver X).left))))
    (hcartC : IsTwoCartesian (HodgeAtoms.schemeStackMap (ψ ≫ ρ)) (HodgeAtoms.schemeStackMap f)
      (aH.vcomp q.left) ((HodgeAtoms.schemeStackMap φ).vcomp aV))
    (hpullC : CategoryTheory.IsPullback ψ f h φ)
    (hfibGenC : ∀ x : f.fiber a, f.fiberι a x ∈ genericPoints C)
    (hψGen : ∀ x : f.fiber a, ψ (f.fiberι a x) ∈ genericPoints U_W)
    (hψWgen : ∀ x : f.fiber a, IsSubstackGenericPointImage X.X W.1.W
      (dmFiniteTypeProperStacks.pointOfScheme X.X U_W
        (aW.vcomp (W.1.W.inclusionOver X).left) (ψ (f.fiberι a x))))
    (hrCcomp : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C).toSchPseudofunctor)
        (G := X.X.toSchPseudofunctor))
      (rC.vcomp g'.left)
      ((HodgeAtoms.schemeStackMap ψ).vcomp
        (aW.vcomp (W.1.W.inclusionOver X).left))))
    (hbranchGen : ∀ x : f.fiber a, IsSubstackGenericPointImage
      (StackOver.twoFibreProduct p g).X (branch x).1.W
        (dmFiniteTypeProperStacks.pointOfScheme (StackOver.twoFibreProduct p g).X C rC
          (f.fiberι a x)))
    (hrCsnd : Nonempty (@Iso _ (Pseudofunctor.StrongTrans.homCategory
        (F := (schemeStack C).toSchPseudofunctor)
        (G := Y'.X.toSchPseudofunctor))
      (rC.vcomp (StackOver.twoFibreProductSnd p g).left)
      ((HodgeAtoms.schemeStackMap f).vcomp rA)))
    (hcover : ∀ Z : {Z : IntegralClosedSubstack (StackOver.twoFibreProduct p g) //
        IsInverseImageComponent g' W.1 Z},
      Classical.choose (reducedImageFactorization hX' hY'
        (StackOver.twoFibreProductSnd p g) hp' Z.1) = T.1 → ∃ x, branch x = Z)
    :
    ∀ x : f.fiber a,
      finitePointFiberDegree rA ((((HodgeAtoms.schemeStackMap (C.fromSpecResidueField (f.fiberι a x)))).vcomp (HodgeAtoms.schemeStackMap f)).vcomp rA) = t := by
  intro x
  have hfa : f (f.fiberι a x) = a := by
    have hmem : f.fiberι a x ∈ Set.range (f.fiberι a) := ⟨x, rfl⟩
    rw [Scheme.Hom.range_fiberι] at hmem
    exact hmem
  set s : Spec (C.residueField (f.fiberι a x)) ⟶ Spec (A.residueField a) :=
    Spec.map (f.residueFieldMap (f.fiberι a x)) ≫
      Spec.map (A.residueFieldCongr hfa).inv with hsdef
  have hs : s ≫ A.fromSpecResidueField a =
      C.fromSpecResidueField (f.fiberι a x) ≫ f := by
    rw [hsdef]
    simp only [Category.assoc, Scheme.residueFieldCongr_inv,
      Scheme.residueFieldCongr_fromSpecResidueField,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  have hassoc : ∀ {P Q R S : StackInGroupoids.{u}}
      (α : StackInGroupoids.Hom P Q) (β : StackInGroupoids.Hom Q R)
      (γ : StackInGroupoids.Hom R S),
      (α.vcomp β).vcomp γ = α.vcomp (β.vcomp γ) := by
    intro P Q R S α β γ
    apply HodgeAtoms.cat_strongTrans_ext
    · intro V
      rfl
    · intro V W v x
      apply heq_of_eq
      erw [Pseudofunctor.StrongTrans.comp_naturality_hom_app,
        Pseudofunctor.StrongTrans.comp_naturality_hom_app,
        Pseudofunctor.StrongTrans.comp_naturality_hom_app,
        Pseudofunctor.StrongTrans.comp_naturality_hom_app]
      simp only [Pseudofunctor.StrongTrans.vcomp, Pseudofunctor.StrongTrans.mkOfOplax,
        Oplax.StrongTrans.vcomp, Oplax.StrongTrans.mkOfOplax, Oplax.OplaxTrans.vcomp,
        Pseudofunctor.StrongTrans.toOplax, Oplax.StrongTrans.toOplax]
      simp
  have hne : finitePointFiberDegree rA
      ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA) ≠ 0 := by
    rw [hdegt]
    exact ne_of_gt hpt
  have hbase := finitePointFiberDegree_baseChange rA
    (Iso.refl (Spec (C.residueField (f.fiberι a x)))) s
    ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA) hne
  have hpoint :
      (HodgeAtoms.schemeStackMap s).vcomp
          ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA) =
        (((HodgeAtoms.schemeStackMap (C.fromSpecResidueField (f.fiberι a x)))).vcomp
          (HodgeAtoms.schemeStackMap f)).vcomp rA := by
    calc (HodgeAtoms.schemeStackMap s).vcomp
            ((HodgeAtoms.schemeStackMap (A.fromSpecResidueField a)).vcomp rA)
        = ((HodgeAtoms.schemeStackMap s).vcomp
            (HodgeAtoms.schemeStackMap (A.fromSpecResidueField a))).vcomp rA :=
          (hassoc _ _ _).symm
      _ = (HodgeAtoms.schemeStackMap (s ≫ A.fromSpecResidueField a)).vcomp rA := by
          rw [schemeStackMap_comp_eq s (A.fromSpecResidueField a)]
      _ = (HodgeAtoms.schemeStackMap
            (C.fromSpecResidueField (f.fiberι a x) ≫ f)).vcomp rA := by
          rw [hs]
      _ = (((HodgeAtoms.schemeStackMap (C.fromSpecResidueField (f.fiberι a x)))).vcomp
            (HodgeAtoms.schemeStackMap f)).vcomp rA := by
          rw [schemeStackMap_comp_eq (C.fromSpecResidueField (f.fiberι a x)) f]
  rw [← hpoint]
  exact hbase.symm.trans hdegt

end HodgeAtoms.Stack
