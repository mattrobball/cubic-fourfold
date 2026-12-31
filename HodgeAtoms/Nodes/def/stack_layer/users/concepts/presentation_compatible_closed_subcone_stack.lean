module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.integral_closed_substack
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.cone_represented_stack_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.CategoryTheory.Bicategory.FunctorBicategory.Pseudo
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.blowup.relative_proj.gluing.quasi_coherent_graded_algebra.graded_algebra_sections
public import HodgeAtoms.Nodes.def.stack_layer.stack_over
public import HodgeAtoms.Nodes.«def».stack_layer.deligne_mumford_stack
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.cone_stack_presentation_public.gradedConeChartIso
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.cone_stack_presentation_public.q
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

/-!
# Presentation-compatible closed subcone stacks

New-layer restatement (stacks over any base scheme `B`, any universe `u`) of the old
`PresentationCompatibleClosedSubconeStack` (stated there over `Spec ℂ`; nothing in it uses the
complex numbers).
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry Bicategory Pseudofunctor
open TauCeti.AlgebraicGeometry DirectSum
open scoped Bicategory CategoryTheory.Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A closed substack of a cone stack `E ⟶ X` over a Deligne–Mumford stack `X` over `B`,
containing the zero section and invariant under a coherent contracting `𝔸¹`-action. On an étale
cover, the presentation atlas is equivariant from the canonical grading-induced action on the
graded cone to the base change of the ambient action. The pullback is a closed cone cut out by
a homogeneous ideal in the actual graded coordinate algebra, and the closed-cone structures
agree under comparisons of presentations. -/
@[blueprint "def.stack_layer.users.concepts.presentation_compatible_closed_subcone_stack"]
structure PresentationCompatibleClosedSubconeStack {B : Scheme.{u}} (X : StackOver B)
    (E : StackInGroupoids.{u}) where
  /-- The base stack `X` is a Deligne–Mumford stack. -/
  isDeligneMumford : IsDeligneMumford X.X
  /-- The projection morphism from the ambient cone stack `E` to the base stack `X`. -/
  p : E.toSchPseudofunctor ⟶ X.X.toSchPseudofunctor
  /-- The coherent contracting affine-line action, including the zero section of `E ⟶ X`. -/
  contractionAction : HodgeAtoms.Cones.PointedContractingA1Action X.X E p X.toBase
  /-- The closed substack `C ↪ E`. -/
  subcone : ClosedSubstack E
  /-- The closed substack contains the zero section of the cone stack. -/
  contains_zero : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : X.X.toSchPseudofunctor.obj T),
    subcone.objects.prop T ((contractionAction.zeroSection.app T).toFunctor.obj x)
  /-- Invariance of the closed subcone stack under the multiplicative `𝔸¹`-action. -/
  contraction_invariant : ∀ (T : LocallyDiscrete Scheme.{u}ᵒᵖ)
    (c : T.as.unop.presheaf.obj (op ⊤)) (e : E.toSchPseudofunctor.obj T),
    subcone.objects.prop T e →
      subcone.objects.prop T ((contractionAction.m T.as.unop c).obj e)
  /-- On an étale cover of `X`, the pullback of `subcone` is cut out in a cone-stack
  presentation by a homogeneous ideal in the presentation's graded coordinate algebra. -/
  homogeneous_ideal_pullback :
    ∃ (U : Scheme.{u})
      (u : (schemeStack U).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor),
      IsRepresentableWith (HoldsViaSome @Etale) u ∧
        IsRepresentableWith (HoldsViaSome @Surjective) u ∧
        ∃ (pres : ConeStackPresentation p U u)
          (sU : U ⟶ B)
          (_hsU : u ≫ X.toBase ≅
            HodgeAtoms.schemeStackMap sU)
          (cone : HodgeAtoms.Cones.Cone U pres.B)
          (h : (((gradedRelativeSpec U).obj (op pres.B.B)).fst).left ⟶ pres.C₁)
          (_hh : IsIso h)
          (_hh_over : h ≫ pres.q =
            (((gradedRelativeSpec U).obj (op pres.B.B)).fst).hom)
          (_hh_charts : ∀ W : U.affineOpens,
            let Q := GradedQuasicoherentAlgebra.toQuasicoherentAlgebra.obj pres.B.B
            let A : CommMon U.Modules := Q.obj
            letI : A.X.IsQuasicoherent := Q.property
            A.relativeSpecCover.f W ≫ h =
              eqToHom (A.relativeSpecCover_X W) ≫
                Spec.map (CommRingCat.ofHom
                  (GradedQuasicoherentAlgebra.gradedSectionsEquiv
                    pres.B.B W.1 W.2).toRingHom) ≫
                (gradedConeChartIso pres.B W).inv ≫ pullback.fst pres.q W.1.ι)
          (pullbackAction : HodgeAtoms.Cones.PointedContractingA1Action (schemeStack U)
            (twoFibreProductStack p u) (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p u)
            (HodgeAtoms.schemeStackMap sU))
          (atlas : HodgeAtoms.Cones.EquivariantMorphism
            (cone.representedStackAction sU) pullbackAction)
          (J_hom : ∀ W : U.affineOpens,
            HomogeneousIdeal (pres.B.B.obj.gradedSectionsGrading W.1))
          (J : pres.C₁.IdealSheafData),
          (let W := twoFibreProductStack p u
           let qU := TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} p u
           let first := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} p u
           ∃ (eProj : pullbackAction.zeroSection ≫ first ≅ u ≫ contractionAction.zeroSection)
             (mProj : ∀ (T : Scheme.{u}) (s : Γ(T, ⊤)),
               pullbackAction.m T s ⋙ (first.app ⟨op T⟩).toFunctor ≅
                 (first.app ⟨op T⟩).toFunctor ⋙ contractionAction.m T s),
             (∀ (T : Scheme.{u}) (y : (schemeStack U).toSchPseudofunctor.obj ⟨op T⟩),
               let e := (pullbackAction.zeroSection.app ⟨op T⟩).toFunctor.obj y
               let η := (eProj.hom.as.app ⟨op T⟩).toNatTrans.app y
               (p.app ⟨op T⟩).toFunctor.map η ≫
                 (contractionAction.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app
                   ((u.app ⟨op T⟩).toFunctor.obj y) =
               e.iso.hom ≫
                 (u.app ⟨op T⟩).toFunctor.map
                   ((pullbackAction.zeroSection_over.hom.as.app ⟨op T⟩).toNatTrans.app y)) ∧
             (∀ (T : Scheme.{u}) (s : Γ(T, ⊤)) (w : W.toSchPseudofunctor.obj ⟨op T⟩),
               (p.app ⟨op T⟩).toFunctor.map ((mProj T s).hom.app w) ≫
                 HodgeAtoms.Cones.scalarOverAt (S := B) (X := X.X) (Z := E) p X.toBase
                   contractionAction.action contractionAction.action_over T s w.fst ≫ w.iso.hom =
               ((pullbackAction.m T s).obj w).iso.hom ≫
                 (u.app ⟨op T⟩).toFunctor.map
                   (HodgeAtoms.Cones.scalarOverAt (S := B) (X := schemeStack U) (Z := W) qU
                     (HodgeAtoms.schemeStackMap sU)
                     pullbackAction.action pullbackAction.action_over T s w)) ∧
             (∀ (T : Scheme.{u}) (w : W.toSchPseudofunctor.obj ⟨op T⟩),
               (first.app ⟨op T⟩).toFunctor.map ((pullbackAction.unitIso T).hom.app w) ≫
                 (mProj T 1).hom.app w =
               (contractionAction.unitIso T).hom.app w.fst) ∧
             (∀ (T : Scheme.{u}) (w : W.toSchPseudofunctor.obj ⟨op T⟩),
               (first.app ⟨op T⟩).toFunctor.map ((pullbackAction.zeroIso T).hom.app w) ≫
                 (eProj.hom.as.app ⟨op T⟩).toNatTrans.app w.snd =
               (mProj T 0).hom.app w ≫ (contractionAction.zeroIso T).hom.app w.fst ≫
                 (contractionAction.zeroSection.app ⟨op T⟩).toFunctor.map w.iso.hom) ∧
             (∀ (T : Scheme.{u}) (s t : Γ(T, ⊤)) (w : W.toSchPseudofunctor.obj ⟨op T⟩),
               (mProj T (s * t)).hom.app w ≫ (contractionAction.assocIso T s t).hom.app w.fst =
               (first.app ⟨op T⟩).toFunctor.map ((pullbackAction.assocIso T s t).hom.app w) ≫
                 (mProj T s).hom.app ((pullbackAction.m T t).obj w) ≫
                 (contractionAction.m T s).map ((mProj T t).hom.app w)) ∧
             (∀ {T T' : Scheme.{u}} (f : T' ⟶ T) (s : Γ(T, ⊤))
                 (w : W.toSchPseudofunctor.obj ⟨op T⟩),
               let w' := (W.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj w
               (HodgeAtoms.Cones.scalarActionPullbackAt (S := B) (X := schemeStack U) (Z := W) qU
                 (HodgeAtoms.schemeStackMap sU) pullbackAction.action f s
                 (pullbackAction.restrictSection f s) w).fst ≫
                 (E.toSchPseudofunctor.map f.op.toLoc).toFunctor.map ((mProj T s).hom.app w) =
               (mProj T' (f.appTop s)).hom.app w' ≫
                 HodgeAtoms.Cones.scalarActionPullbackAt (S := B) (X := X.X) (Z := E) p X.toBase
                   contractionAction.action f s (contractionAction.restrictSection f s) w.fst)) ∧
          atlas.φ = HodgeAtoms.schemeStackMap h ≫ pres.π_pullback ∧
          (∀ (W W' : U.affineOpens) (h₀ : W'.1 ≤ W.1),
            Ideal.map (pres.B.B.obj.restrictGradedSectionsGradedHom (homOfLE h₀)).toRingHom
              (J_hom W).toIdeal = (J_hom W').toIdeal) ∧
          (∀ W : U.affineOpens,
            Ideal.map
              (Scheme.ΓSpecIso
                (CommRingCat.of (⨁ n, Γ(pres.B.B.obj.X n, W.1)))).hom.hom
              ((J.comap ((gradedConeChartIso pres.B W).inv ≫
                pullback.fst pres.q W.1.ι)).ideal ⟨⊤, isAffineOpen_top _⟩) =
              (J_hom W).toIdeal) ∧
          (letI : subcone.objects.IsClosedUnderMapObj := subcone.isClosedUnderMapObj
           ∃ toSubcone : StackInGroupoids.Hom (schemeStack J.subscheme) subcone.toStack,
             IsTwoCartesian toSubcone (HodgeAtoms.schemeStackMap J.subschemeι)
               subcone.objects.ι pres.π)
  /-- The local closed-cone structures agree under the presentation identifications. -/
  presentation_compatible :
    ∀ (U : Scheme.{u}) (u : (schemeStack U).toSchPseudofunctor ⟶ X.X.toSchPseudofunctor)
      (pres₁ pres₂ : ConeStackPresentation p U u)
      (f : pres₁.C₁ ⟶ pres₂.C₁),
      f ≫ pres₂.q = pres₁.q →
      Nonempty (HodgeAtoms.schemeStackMap f ≫ pres₂.π ≅ pres₁.π) →
      Nonempty (HodgeAtoms.schemeStackMap f ≫ pres₂.π_pullback ≅ pres₁.π_pullback) →
      ∀ (J₁ : pres₁.C₁.IdealSheafData) (J₂ : pres₂.C₁.IdealSheafData),
        (letI : subcone.objects.IsClosedUnderMapObj := subcone.isClosedUnderMapObj
         ∃ toSubcone : StackInGroupoids.Hom (schemeStack J₁.subscheme) subcone.toStack,
           IsTwoCartesian toSubcone (HodgeAtoms.schemeStackMap J₁.subschemeι)
             subcone.objects.ι pres₁.π) →
        (letI : subcone.objects.IsClosedUnderMapObj := subcone.isClosedUnderMapObj
         ∃ toSubcone : StackInGroupoids.Hom (schemeStack J₂.subscheme) subcone.toStack,
           IsTwoCartesian toSubcone (HodgeAtoms.schemeStackMap J₂.subschemeι)
             subcone.objects.ι pres₂.π) →
        J₁ = J₂.comap f

end HodgeAtoms.Stack
