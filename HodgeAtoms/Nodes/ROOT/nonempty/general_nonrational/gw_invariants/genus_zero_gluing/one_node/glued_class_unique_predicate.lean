module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.prestable_theory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_stable_map_target_absolute_lift.api
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack.hom_schemeStack_eq_of_iso
public import HodgeAtoms.Nodes.Concepts.strongTrans_vcomp_assoc
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section
open CategoryTheory CategoryTheory.Limits Opposite Bicategory AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack

set_option synthInstance.maxSize 512

local notation "Cell(" Y "," X ";" f "," g ")" => @Iso _
  (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor Y) (G := StackInGroupoids.toSchPseudofunctor X)) f g

/-- The comparison predicate for a prestable theory `S`: a square `(p, q)` admits
fibrewise equivalences `f`, `g` to the square of `S`, intertwining the maps and the
structure maps (the latter pinned by the canonical slice structure map). -/
def prestableTheoryPredicate {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (S : PrestableTheory Y n β) :
    ∀ {B C : StackInGroupoids.{0}},
      StackInGroupoids.Hom (stableMapDMRealization Y n β).X B →
      StackInGroupoids.Hom C B → Prop :=
  fun {B C} p q =>
    ∃ (f : StackInGroupoids.Hom B S.B) (g : StackInGroupoids.Hom C S.C)
      (bB : StackInGroupoids.Hom B (schemeStack (Spec (.of ℂ))))
      (hB : StackInGroupoids.Hom C (schemeStack (Spec (.of ℂ))))
      (hC : sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) =
        C.toSchPseudofunctor),
      (∀ V : Scheme.{0}, ((f.app (.mk (op V))).toFunctor).IsEquivalence) ∧
      (∀ V : Scheme.{0}, ((g.app (.mk (op V))).toFunctor).IsEquivalence) ∧
      f.vcomp S.theory.b = bB ∧
      p.vcomp bB = (stableMapDMRealization Y n β).toBase ∧
      q.vcomp bB = hB ∧
      g.vcomp S.theory.h = hB ∧
      (TauCeti.Stack.twoFiberProduct.snd p q).vcomp hB =
        (TauCeti.Stack.twoFiberProduct.fst p q).vcomp
          (stableMapDMRealization Y n β).toBase ∧
      hB = Eq.rec (motive := fun P _ => P ⟶ (schemeStack (Spec (.of ℂ))).toSchPseudofunctor)
        (sliceToBase ((universalPrestableCurve.{0} n).over (Spec (.of ℂ)))) hC ∧
      Nonempty (Cell((stableMapDMRealization Y n β).X, S.B; p.vcomp f, S.p)) ∧
      Nonempty (Cell(C, S.B; q.vcomp f, g.vcomp S.q))

/-- The predicate holds for the theory's own square, with identity comparisons. -/
theorem prestableTheoryPredicate_self {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (S : PrestableTheory Y n β) : prestableTheoryPredicate S S.p S.q := by
  obtain ⟨hC, hh⟩ := IsUniversalStableMapTargetAbsoluteLift.eq_sliceToBase Y n β S.p S.q
    S.theory.h S.theory.F S.theory.valid.1
  obtain ⟨hq⟩ := S.theory.valid.2.1
  have hqeq : S.q.vcomp S.theory.b = S.theory.h := hom_schemeStack_eq_of_iso hq
  obtain ⟨hp⟩ := S.theory.valid.2.2.1
  have hpeq : S.p.vcomp S.theory.b = (stableMapDMRealization Y n β).toBase :=
    hom_schemeStack_eq_of_iso hp
  -- Isomorphic maps into a scheme stack from an arbitrary pseudofunctor are equal.
  have eqOfIso : ∀ {F : SchPseudofunctor.{0}}
      {f f' : Pseudofunctor.StrongTrans F (schemeStack (Spec (.of ℂ))).toSchPseudofunctor},
      @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := F)
        (G := (schemeStack (Spec (.of ℂ))).toSchPseudofunctor)) f f' → f = f' := by
    intro F f f' e
    have sub : ∀ (V : LocallyDiscrete Scheme.{0}ᵒᵖ)
        (a b : (schemeStack (Spec (.of ℂ))).toSchPseudofunctor.obj V) (u v : a ⟶ b),
        u = v := fun V a b u v => Discrete.hom_eq (X := a.down) (Y := b.down)
    cases f with
    | mk app nat nn nid ncomp =>
    cases f' with
    | mk app' nat' nn' nid' ncomp' =>
    have happ : app = app' := by
      funext T
      apply Cat.Hom.ext
      refine CategoryTheory.Functor.ext (fun x => ?_) (fun x y u => sub _ _ _ _ _)
      have u := (e.hom.as.app T).toNatTrans.app x
      exact ULift.ext (Discrete.ext (Discrete.eq_of_hom
        (X := ((app T).toFunctor.obj x).down) (Y := ((app' T).toFunctor.obj x).down) u))
    subst happ
    have hnat : @nat = @nat' := by
      funext a b g
      apply Iso.ext
      apply Cat.Hom₂.ext
      ext x
      exact sub _ _ _ _ _
    subst hnat
    rfl
  refine ⟨𝟙 S.B, 𝟙 S.C, S.theory.b, S.theory.h, hC, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hh, ?_, ?_⟩
  · intro V
    exact inferInstanceAs ((𝟭 _).IsEquivalence)
  · intro V
    exact inferInstanceAs ((𝟭 _).IsEquivalence)
  · apply eqOfIso
    exact Pseudofunctor.StrongTrans.leftUnitor S.theory.b
  · exact hpeq
  · exact hqeq
  · apply eqOfIso
    exact Pseudofunctor.StrongTrans.leftUnitor S.theory.h
  · apply eqOfIso
    exact eqToIso (congrArg (Pseudofunctor.StrongTrans.vcomp
        (TauCeti.Stack.twoFiberProduct.snd S.p S.q)) hqeq.symm) ≪≫
      eqToIso (strongTrans_vcomp_assoc _ _ _).symm ≪≫
      Bicategory.whiskerRightIso (twoFibreProductComm S.p S.q).symm S.theory.b ≪≫
      eqToIso (strongTrans_vcomp_assoc _ _ _) ≪≫
      eqToIso (congrArg (Pseudofunctor.StrongTrans.vcomp
        (TauCeti.Stack.twoFiberProduct.fst S.p S.q)) hpeq)
  · exact ⟨Pseudofunctor.StrongTrans.rightUnitor S.p⟩
  · exact ⟨Pseudofunctor.StrongTrans.rightUnitor S.q ≪≫ (Pseudofunctor.StrongTrans.leftUnitor S.q).symm⟩

attribute [local instance] degreeStableMapProperty_isClosed

/-- Unpacking the universal square of a prestable theory `S` with its comparison
predicate: the canonical slice square, the fibrewise equivalences from the canonical
stacks to those of `S`, and the intertwining data. -/
theorem prestableTheoryPredicate_unpack {Y : SmoothProjectiveComplexVariety} {n : ℕ}
    {β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)}
    (S : PrestableTheory Y n β) :
    ∃ (hBG : ∀ T : (Over (Spec (.of ℂ)))ᵒᵖ,
        IsGroupoid ((prestableCurveStack n (Spec (.of ℂ))).obj ⟨T⟩))
      (hBS : (prestableCurveStack n (Spec (.of ℂ))).IsStack
        (Scheme.fppfTopology.over (Spec (.of ℂ))))
      (hCG : ∀ T : (Over (Spec (.of ℂ)))ᵒᵖ,
        IsGroupoid (((universalPrestableCurve.{0} n).over (Spec (.of ℂ))).obj ⟨T⟩))
      (hCS : ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))).IsStack
        (Scheme.fppfTopology.over (Spec (.of ℂ))))
      (p₀ : (degreeStableMapProperty Y n β).fullsubcategory ⟶
        prestableCurveStack n (Spec (.of ℂ)))
      (mp : liftStrongTrans.{1} p₀ ≫ markedCurveStackLiftToFamilies n (Spec (.of ℂ)) ≅
        degreeForgetfulMorphism Y n β)
      (iM : (degreeStableMapProperty Y n β).fullsubcategory ⟶
        (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
          (sliceExtension (degreeStableMapProperty Y n β).fullsubcategory))
      (iB : prestableCurveStack n (Spec (.of ℂ)) ⟶
        (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
          (sliceExtension (prestableCurveStack n (Spec (.of ℂ)))))
      (iC : ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) ⟶
        (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.comp
          (sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ)))))
      (p : sliceExtension (degreeStableMapProperty Y n β).fullsubcategory ⟶
        sliceExtension (prestableCurveStack n (Spec (.of ℂ))))
      (q : sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) ⟶
        sliceExtension (prestableCurveStack n (Spec (.of ℂ))))
      (ip : iM ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft p ≅ p₀ ≫ iB)
      (iq : iC ≫ (Over.forget (Spec (.of ℂ))).op.toPseudofunctor.whiskerLeft q ≅
        ((universalPrestableCurve.{0} n).projectionOver (Spec (.of ℂ))) ≫ iB)
      (hiM : IsSliceInclusion.{1, 0, 0, 1}
        (degreeStableMapProperty Y n β).fullsubcategory iM)
      (hiB : IsSliceInclusion.{1, 0, 0, 1} (prestableCurveStack n (Spec (.of ℂ))) iB)
      (hiC : IsSliceInclusion.{1, 0, 0, 1}
        ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) iC)
      (f : StackInGroupoids.Hom
        (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X S.B)
      (g : StackInGroupoids.Hom
        (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X
        S.C)
      (bB : StackInGroupoids.Hom
        (StackOver.ofSlice (prestableCurveStack n (Spec (.of ℂ))) hBG hBS).X
        (schemeStack (Spec (.of ℂ))))
      (hB : StackInGroupoids.Hom
        (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG hCS).X
        (schemeStack (Spec (.of ℂ))))
      (hC : sliceExtension ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) =
        (StackOver.ofSlice ((universalPrestableCurve.{0} n).over (Spec (.of ℂ))) hCG
          hCS).X.toSchPseudofunctor),
      (∀ V : Scheme.{0}, ((f.app (.mk (op V))).toFunctor).IsEquivalence) ∧
      (∀ V : Scheme.{0}, ((g.app (.mk (op V))).toFunctor).IsEquivalence) ∧
      f.vcomp S.theory.b = bB ∧
      q.vcomp bB = hB ∧
      g.vcomp S.theory.h = hB ∧
      hB = Eq.rec (motive := fun P _ => P ⟶ (schemeStack (Spec (.of ℂ))).toSchPseudofunctor)
        (sliceToBase ((universalPrestableCurve.{0} n).over (Spec (.of ℂ)))) hC ∧
      Nonempty (Cell((stableMapDMRealization Y n β).X, S.B; p.vcomp f, S.p)) ∧
      Nonempty (Cell((StackOver.ofSlice ((universalPrestableCurve.{0} n).over
        (Spec (.of ℂ))) hCG hCS).X, S.B; q.vcomp f, g.vcomp S.q)) := by
  have h := S.universal _ (prestableTheoryPredicate_self S)
  rw [stableMapUniversalSquareWith_eq] at h
  refine Exists.elim h fun p₀ h => Exists.elim h fun mp h => Exists.elim h fun hBG h =>
    Exists.elim h fun hBS h => Exists.elim h fun hCG h => Exists.elim h fun hCS h => ?_
  refine Exists.elim h fun iM h => Exists.elim h fun iB h => Exists.elim h fun iC h =>
    Exists.elim h fun p h => Exists.elim h fun q h => Exists.elim h fun bCurve h =>
    Exists.elim h fun ib h => Exists.elim h fun ip h => Exists.elim h fun iq h => ?_
  refine Exists.elim h.2.2.2.2.2.2.2.2.2.2.2 fun f k => Exists.elim k fun g k =>
    Exists.elim k fun bB k => Exists.elim k fun hB k => Exists.elim k fun hC k => ?_
  exact ⟨hBG, hBS, hCG, hCS, p₀, mp, iM, iB, iC, p, q, ip, iq, h.1, h.2.1, h.2.2.1,
    f, g, bB, hB, hC, k.1, k.2.1, k.2.2.1, k.2.2.2.2.1, k.2.2.2.2.2.1,
    k.2.2.2.2.2.2.2.1, k.2.2.2.2.2.2.2.2.1, k.2.2.2.2.2.2.2.2.2⟩


end HodgeAtoms.Stack
