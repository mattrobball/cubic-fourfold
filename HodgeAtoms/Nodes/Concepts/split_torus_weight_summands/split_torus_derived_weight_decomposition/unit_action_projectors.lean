module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent.square_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.transported_cocycle
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.inverse_pullback
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.tensor_family
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.projectors_abstract
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.degree_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.derived_sheaf_monoidal_closed_public.derivedSheafMonoidalClosed
import TauCeti.Algebra.Homology.DerivedCategory.Coproduct

/-!
# Orthogonality of projectors read off from a descent isomorphism by unit actions
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "OO" Z:max =>
  SheafOfModules.unit (ringCatSheaf (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor Z)))

/-- If a descent isomorphism satisfies the cocycle equation and the two derived projection-formula
decompositions are given by unit actions which pull back compatibly along the faces, then the
projectors read off from the isomorphism are orthogonal idempotents. If moreover the unit actions
are invertible, then on the image of a projector the isomorphism is the corresponding unit action. -/
theorem unitActionCoaction_comp {X P Q R : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (hP : IsDeligneMumford P) (hQ : IsDeligneMumford Q) (hR : IsDeligneMumford R)
    (p smul : StackInGroupoids.Hom P X) (q : StackInGroupoids.Hom Q P)
    (a : StackInGroupoids.Hom R Q) (ainv : StackInGroupoids.Hom Q R)
    (d₀ d₁ d₂ : StackInGroupoids.Hom R P)
    (hcomp : Pseudofunctor.StrongTrans.vcomp a q = d₀)
    (hinv₁ : Pseudofunctor.StrongTrans.vcomp a ainv =
      Pseudofunctor.StrongTrans.id R.toSchPseudofunctor)
    (hinv₂ : Pseudofunctor.StrongTrans.vcomp ainv a =
      Pseudofunctor.StrongTrans.id Q.toSchPseudofunctor)
    (H₀₁ : Pseudofunctor.StrongTrans.vcomp d₁ p = Pseudofunctor.StrongTrans.vcomp d₀ p)
    (H₀₂ : Pseudofunctor.StrongTrans.vcomp d₀ smul = Pseudofunctor.StrongTrans.vcomp d₂ p)
    (H₂₁ : Pseudofunctor.StrongTrans.vcomp d₂ smul = Pseudofunctor.StrongTrans.vcomp d₁ smul)
    (hap : smul = p)
    (K : DerivedCategory.{u + 1} (DifferentialStackModules X))
    (θ : (dmStackDerivedPullback p hX hP).obj K ≅ (dmStackDerivedPullback smul hX hP).obj K)
    (hθ : (dmStackDerivedPullback d₁ hP hR).mapIso θ =
      dmDerivedCocycleIso hX hP hR inferInstance inferInstance inferInstance H₀₁ H₀₂ H₂₁ K θ)
    {I : Type} [DecidableEq I]
    (χP : I → (OO P ⟶ OO P)) (χQ : I → (OO Q ⟶ OO Q)) (χ₀ χ₂ : I → (OO R ⟶ OO R))
    (h₀ : ∀ (m : I) (M : DerivedCategory.{u + 1} (DifferentialStackModules P)),
      (dmStackDerivedPullback d₀ hP hR).map (derivedUnitAction (χP m) M) =
        derivedUnitAction (χ₀ m) ((dmStackDerivedPullback d₀ hP hR).obj M))
    (h₁ : ∀ (m : I) (M : DerivedCategory.{u + 1} (DifferentialStackModules P)),
      (dmStackDerivedPullback d₁ hP hR).map (derivedUnitAction (χP m) M) =
        derivedUnitAction (χ₀ m ≫ χ₂ m) ((dmStackDerivedPullback d₁ hP hR).obj M))
    (h₂ : ∀ (m : I) (M : DerivedCategory.{u + 1} (DifferentialStackModules P)),
      (dmStackDerivedPullback d₂ hP hR).map (derivedUnitAction (χP m) M) =
        derivedUnitAction (χ₂ m) ((dmStackDerivedPullback d₂ hP hR).obj M))
    (ha : ∀ (m : I) (M : DerivedCategory.{u + 1} (DifferentialStackModules Q)),
      (dmStackDerivedPullback a hQ hR).map (derivedUnitAction (χQ m) M) =
        derivedUnitAction (χ₂ m) ((dmStackDerivedPullback a hQ hR).obj M))
    {Rp : DerivedCategory.{u + 1} (DifferentialStackModules P) ⥤
      DerivedCategory.{u + 1} (DifferentialStackModules X)}
    (a₁ : dmStackDerivedPullback p hX hP ⊣ Rp)
    {Rq : DerivedCategory.{u + 1} (DifferentialStackModules Q) ⥤
      DerivedCategory.{u + 1} (DifferentialStackModules P)}
    (a₂ : dmStackDerivedPullback q hP hQ ⊣ Rq)
    {G : DifferentialStackModules X} (icX : I → (OO X ⟶ G)) (prX : I → (G ⟶ OO X))
    (hcX : ∀ m n : I, icX m ≫ prX n = if m = n then 𝟙 _ else 0)
    (hGX : IsColimit (Cofan.mk G fun i : ULift.{u + 1} I => icX i.down))
    {GP : DifferentialStackModules P} (icP : I → (OO P ⟶ GP)) (prP : I → (GP ⟶ OO P))
    (hcP : ∀ m n : I, icP m ≫ prP n = if m = n then 𝟙 _ else 0)
    (e₁ : Rp.obj ((dmStackDerivedPullback p hX hP).obj K) ≅
      K ⊗ (DerivedCategory.singleFunctor (DifferentialStackModules X) 0).obj G)
    (hinc : ∀ m : I, (ρ_ K).inv ≫ (K ◁ ((HodgeAtoms.Stack.etaleDerivedTensorUnitIso X).hom ≫
          (DerivedCategory.singleFunctor (DifferentialStackModules X) 0).map (icX m))) ≫ e₁.inv =
        a₁.homEquiv K ((dmStackDerivedPullback p hX hP).obj K)
          (derivedUnitAction (χP m) ((dmStackDerivedPullback p hX hP).obj K)))
    (e₂ : Rq.obj ((dmStackDerivedPullback q hP hQ).obj ((dmStackDerivedPullback p hX hP).obj K)) ≅
      (dmStackDerivedPullback p hX hP).obj K ⊗
        (DerivedCategory.singleFunctor (DifferentialStackModules P) 0).obj GP)
    (hinc₂ : ∀ m : I, (ρ_ ((dmStackDerivedPullback p hX hP).obj K)).inv ≫
          (((dmStackDerivedPullback p hX hP).obj K) ◁
            ((HodgeAtoms.Stack.etaleDerivedTensorUnitIso P).hom ≫
              (DerivedCategory.singleFunctor (DifferentialStackModules P) 0).map (icP m))) ≫
          e₂.inv =
        a₂.homEquiv ((dmStackDerivedPullback p hX hP).obj K)
          ((dmStackDerivedPullback q hP hQ).obj ((dmStackDerivedPullback p hX hP).obj K))
          (derivedUnitAction (χQ m)
            ((dmStackDerivedPullback q hP hQ).obj ((dmStackDerivedPullback p hX hP).obj K))))
    (hnat : ∀ f : K ⟶ K, Rp.map ((dmStackDerivedPullback p hX hP).map f) ≫ e₁.hom =
      e₁.hom ≫ (f ⊗ₘ 𝟙 ((DerivedCategory.singleFunctor (DifferentialStackModules X) 0).obj G)))
    (e : I → (K ⟶ K))
    (he : ∀ n : I, e n =
      a₁.homEquiv K ((dmStackDerivedPullback p hX hP).obj K)
          (θ.hom ≫ (dmStackDerivedPullbackEqualityAppIso smul p hap hX hP K).hom) ≫ e₁.hom ≫
        (𝟙 K ⊗ₘ ((DerivedCategory.singleFunctor (DifferentialStackModules X) 0).map (prX n) ≫
          (HodgeAtoms.Stack.etaleDerivedTensorUnitIso X).inv)) ≫ (ρ_ K).hom)
    :
    (∀ χ ψ : I, e χ ≫ e ψ = if ψ = χ then e χ else 0) ∧
    ∀ ν : I → I, (∀ m, ν (ν m) = m) →
      (∀ m, derivedUnitAction (χP m) ((dmStackDerivedPullback p hX hP).obj K) ≫
        derivedUnitAction (χP (ν m)) ((dmStackDerivedPullback p hX hP).obj K) = 𝟙 _) →
      (∀ f : (dmStackDerivedPullback p hX hP).obj K ⟶ (dmStackDerivedPullback p hX hP).obj K,
        Rq.map ((dmStackDerivedPullback q hP hQ).map f) ≫ e₂.hom =
          e₂.hom ≫ (f ⊗ₘ
            𝟙 ((DerivedCategory.singleFunctor (DifferentialStackModules P) 0).obj GP))) →
      ∀ χ : I,
        (dmStackDerivedPullback p hX hP).map (e χ) ≫
            θ.hom ≫ (dmStackDerivedPullbackEqualityAppIso smul p hap hX hP K).hom =
          (dmStackDerivedPullback p hX hP).map (e χ) ≫
            derivedUnitAction (χP χ) ((dmStackDerivedPullback p hX hP).obj K) ∧
        (θ.hom ≫ (dmStackDerivedPullbackEqualityAppIso smul p hap hX hP K).hom) ≫
            (dmStackDerivedPullback p hX hP).map (e χ) =
          (dmStackDerivedPullback p hX hP).map (e χ) ≫
            derivedUnitAction (χP χ) ((dmStackDerivedPullback p hX hP).obj K) := by
  have : (dmStackDerivedPullback a hQ hR).IsEquivalence :=
    dmStackDerivedPullback_isEquivalence_of_inverse a ainv hinv₁ hinv₂ hQ hR
  obtain ⟨er⟩ := nonempty_dmStackDerivedPullback_comp_iso q a d₀ hcomp hP hQ hR
  obtain ⟨θm, θb, hcoc⟩ :=
    dmDerivedCocycleIso_faces hX hP hR H₀₁ H₀₂ H₂₁ hap K θ hθ
  have hconj : ∀ {A B : DerivedCategory.{u + 1} (DifferentialStackModules R)} (i : A ≅ B)
      (c : OO R ⟶ OO R), i.hom ≫ derivedUnitAction c B ≫ i.inv = derivedUnitAction c A := by
    intro A B i c
    rw [← Category.assoc, ← derivedUnitAction_naturality, Category.assoc, i.hom_inv_id,
      Category.comp_id]
  have hb : ∀ m : I, θb.hom.app K ≫ (dmStackDerivedPullback d₂ hP hR).map
        (derivedUnitAction (χP m) ((dmStackDerivedPullback p hX hP).obj K)) ≫ θb.inv.app K =
      derivedUnitAction (χ₂ m)
        ((dmStackDerivedPullback d₀ hP hR).obj ((dmStackDerivedPullback p hX hP).obj K)) := by
    intro m
    rw [h₂]
    exact hconj (θb.app K) _
  have hm : ∀ m : I, θm.hom.app K ≫ (dmStackDerivedPullback d₁ hP hR).map
        (derivedUnitAction (χP m) ((dmStackDerivedPullback p hX hP).obj K)) ≫ θm.inv.app K =
      (dmStackDerivedPullback d₀ hP hR).map
          (derivedUnitAction (χP m) ((dmStackDerivedPullback p hX hP).obj K)) ≫
        derivedUnitAction (χ₂ m)
          ((dmStackDerivedPullback d₀ hP hR).obj ((dmStackDerivedPullback p hX hP).obj K)) := by
    intro m
    rw [h₁, h₀]
    refine (hconj (θm.app K) _).trans ?_
    exact derivedUnitAction_comp _
  have hA : ∀ m : I, (dmStackDerivedPullback a hQ hR).map (derivedUnitAction (χQ m)
        ((dmStackDerivedPullback q hP hQ).obj ((dmStackDerivedPullback p hX hP).obj K))) =
      er.hom.app ((dmStackDerivedPullback p hX hP).obj K) ≫
        derivedUnitAction (χ₂ m)
          ((dmStackDerivedPullback d₀ hP hR).obj ((dmStackDerivedPullback p hX hP).obj K)) ≫
        er.inv.app ((dmStackDerivedPullback p hX hP).obj K) := by
    intro m
    rw [ha]
    exact (hconj (er.app ((dmStackDerivedPullback p hX hP).obj K)) _).symm
  obtain ⟨hcY⟩ := derivedSheafMonoidalClosed (structureSheafCommRing X.toSchPseudofunctor)
  obtain ⟨hcP'⟩ := derivedSheafMonoidalClosed (structureSheafCommRing P.toSchPseudofunctor)
  let := hcY
  let := hcP'
  have : (tensorLeft K).IsLeftAdjoint := (ihom.adjunction K).isLeftAdjoint
  have : (tensorLeft ((dmStackDerivedPullback p hX hP).obj K)).IsLeftAdjoint :=
    (ihom.adjunction ((dmStackDerivedPullback p hX hP).obj K)).isLeftAdjoint
  have : (dmStackDerivedPullback p hX hP).IsLeftAdjoint := a₁.isLeftAdjoint
  have hip := fun m n : I => tensorUnitFamily_retraction
    (DerivedCategory.singleFunctor (DifferentialStackModules X) 0) K icX prX hcX
    (HodgeAtoms.Stack.etaleDerivedTensorUnitIso X) m n
  have hip₂ := fun m n : I => tensorUnitFamily_retraction
    (DerivedCategory.singleFunctor (DifferentialStackModules P) 0)
    ((dmStackDerivedPullback p hX hP).obj K) icP prP hcP
    (HodgeAtoms.Stack.etaleDerivedTensorUnitIso P) m n
  have hext : ∀ {W : DerivedCategory.{u + 1} (DifferentialStackModules P)}
      (f g : (dmStackDerivedPullback p hX hP).obj
        (K ⊗ (DerivedCategory.singleFunctor (DifferentialStackModules X) 0).obj G) ⟶ W),
      (∀ m : I, (dmStackDerivedPullback p hX hP).map ((ρ_ K).inv ≫
          (K ◁ ((HodgeAtoms.Stack.etaleDerivedTensorUnitIso X).hom ≫
            (DerivedCategory.singleFunctor (DifferentialStackModules X) 0).map (icX m)))) ≫ f =
        (dmStackDerivedPullback p hX hP).map ((ρ_ K).inv ≫
          (K ◁ ((HodgeAtoms.Stack.etaleDerivedTensorUnitIso X).hom ≫
            (DerivedCategory.singleFunctor (DifferentialStackModules X) 0).map (icX m)))) ≫ g) →
      f = g := by
    intro W f g h
    have : PreservesColimitsOfShape (Discrete (ULift.{u + 1} I))
        (DerivedCategory.singleFunctor (DifferentialStackModules X) 0) :=
      preservesColimitsOfShape_of_natIso
        (DerivedCategory.singleFunctorIsoCompQ (DifferentialStackModules X) 0).symm
    have := preservesColimitsOfSize_derived_tensorRight
      (structureSheafCommRing X.toSchPseudofunctor) K (ULift.{u + 1} I)
    have : PreservesColimitsOfShape (Discrete (ULift.{u + 1} I)) (tensorLeft K) :=
      preservesColimitsOfShape_of_natIso (BraidedCategory.tensorLeftIsoTensorRight K).symm
    have : PreservesColimitsOfSize.{u + 1, u + 1} (dmStackDerivedPullback p hX hP) :=
      a₁.leftAdjoint_preservesColimits
    exact tensorUnitFamily_hom_ext (DerivedCategory.singleFunctor (DifferentialStackModules X) 0)
      (dmStackDerivedPullback p hX hP) K (fun i : ULift.{u + 1} I => icX i.down) hGX
      (HodgeAtoms.Stack.etaleDerivedTensorUnitIso X) f g (fun i => h i.down)
  have htail : ∀ (f : K ⟶ K) (n : I),
      (f ⊗ₘ 𝟙 ((DerivedCategory.singleFunctor (DifferentialStackModules X) 0).obj G)) ≫
        ((𝟙 K ⊗ₘ ((DerivedCategory.singleFunctor (DifferentialStackModules X) 0).map (prX n) ≫
          (HodgeAtoms.Stack.etaleDerivedTensorUnitIso X).inv)) ≫ (ρ_ K).hom) =
      ((𝟙 K ⊗ₘ ((DerivedCategory.singleFunctor (DifferentialStackModules X) 0).map (prX n) ≫
          (HodgeAtoms.Stack.etaleDerivedTensorUnitIso X).inv)) ≫ (ρ_ K).hom) ≫ f := by
    intro f n
    rw [← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id,
      Category.id_comp, Category.assoc, ← MonoidalCategory.rightUnitor_naturality,
      ← Category.assoc, ← MonoidalCategory.tensorHom_id,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  refine ⟨fun χ ψ => coactionProjector_comp_of_cocycle a₁ a₂ (dmStackDerivedPullback d₁ hP hR)
    (dmStackDerivedPullback d₂ hP hR) (dmStackDerivedPullback d₀ hP hR)
    (dmStackDerivedPullback a hQ hR) er θm θb _ _ hip e₁ _
    (fun m => (Category.assoc _ _ _).trans (hinc m)) hext _ _ hip₂ e₂ _
    (fun m => (Category.assoc _ _ _).trans (hinc₂ m)) _ hA hb hm _ hcoc
    (fun f => f ⊗ₘ 𝟙 ((DerivedCategory.singleFunctor (DifferentialStackModules X) 0).obj G))
    hnat htail e he χ ψ, ?_⟩
  intro ν hν hsν hnat₂ χ
  have hpost : ∀ (n : I) (w : (dmStackDerivedPullback p hX hP).obj K ⟶
      (dmStackDerivedPullback p hX hP).obj K),
      Rq.map ((dmStackDerivedPullback q hP hQ).map w) ≫ e₂.hom ≫
          ((𝟙 ((dmStackDerivedPullback p hX hP).obj K) ⊗ₘ
            ((DerivedCategory.singleFunctor (DifferentialStackModules P) 0).map (prP n) ≫
              (HodgeAtoms.Stack.etaleDerivedTensorUnitIso P).inv)) ≫ (ρ_ ((dmStackDerivedPullback p hX hP).obj K)).hom) =
        e₂.hom ≫ ((𝟙 ((dmStackDerivedPullback p hX hP).obj K) ⊗ₘ
            ((DerivedCategory.singleFunctor (DifferentialStackModules P) 0).map (prP n) ≫
              (HodgeAtoms.Stack.etaleDerivedTensorUnitIso P).inv)) ≫ (ρ_ ((dmStackDerivedPullback p hX hP).obj K)).hom) ≫ w := by
    intro n w
    rw [reassoc_of% (hnat₂ w), ← Category.assoc (w ⊗ₘ _),
      MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id,
      Category.id_comp, Category.assoc, ← MonoidalCategory.rightUnitor_naturality,
      ← Category.assoc (𝟙 _ ⊗ₘ _), ← MonoidalCategory.tensorHom_id,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
  exact coactionProjector_monomial_of_cocycle a₁ a₂ (dmStackDerivedPullback d₁ hP hR)
    (dmStackDerivedPullback d₂ hP hR) (dmStackDerivedPullback d₀ hP hR)
    (dmStackDerivedPullback a hQ hR) er θm θb _ _ hip e₁ _
    (fun m => (Category.assoc _ _ _).trans (hinc m)) hext _ _ hip₂ e₂ _
    (fun m => (Category.assoc _ _ _).trans (hinc₂ m)) _ hA hb hm _ hcoc
    hpost (fun _ w => derivedUnitAction_naturality w) ν hν hsν
    (fun f => f ⊗ₘ 𝟙 ((DerivedCategory.singleFunctor (DifferentialStackModules X) 0).obj G))
    hnat htail e he χ

end HodgeAtoms
