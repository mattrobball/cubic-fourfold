module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairPointPreimage_open_dense
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field_public.coarsePairSectionToRationalGerm
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.rational_section.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_chart
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs_map_surjective_representative_descent_atlas_descent_invariant_descent_descent_to_open
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs_map_surjective_representative_descent_atlas_descent_invariant_descent_coarse_restrict
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat
import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct
import Mathlib.AlgebraicGeometry.AffineSpace

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack.IntegralSubstack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Restriction of the categorical quotient to the chart: a global function on `D`
invariant under every pair of maps `T ⟶ D` whose composites to `W` through the
atlas are isomorphic is the pullback of a global function on `U` along `q`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.substack_function_field.coarse_pair_all_regular_germs.map_surjective.representative_descent.atlas_descent.invariant_descent"]
theorem coarsePair_allRegularGerms_mapSurjective_representativeDescent_atlasDescent_invariantDescent {B : Scheme.{u}}
    (X : StackOver B)
    (W : IntegralClosedSubstack X) (M : AlgSpace.{u})
    (hDM : IsDeligneMumford W.W.toStack)
    (hSep : dmFiniteTypeProperStacks.IsSeparatedStack (W.W.toStackOver X))
    (hFT : dmFiniteTypeProperStacks.IsFiniteTypeStack (W.W.toStackOver X))
    (π : StackInGroupoids.Hom W.W.toStack (ofAlgSpace M))
    (hc : coarseModuliSpaceDMStack (W.W.toStackOver X) hDM hSep hFT M π)
    (V : Scheme.{u}) (hV : IsAffine V ∧ Nonempty V ∧ IsIntegral V)
    (j : yoneda.obj V ⟶ M.obj) (hj : (@IsOpenImmersion).presheaf j)
    (U : { U : Scheme.{u} // IsAffine U ∧ Nonempty U })
    (i : U.1 ⟶ V) [IsOpenImmersion i]
    (T0 D : Scheme.{u})
    (p0 : StackInGroupoids.Hom (schemeStack T0) W.W.toStack)
    (hEt0 : IsRepresentableWith (HoldsViaSome @Etale) p0)
    (hSurj0 : IsRepresentableWith (HoldsViaSome @Surjective) p0)
    (ι : D ⟶ T0) (hι : IsOpenImmersion ι) (q : D ⟶ U.1)
    (hpb : IsPullback (yoneda.map q) (yoneda.map ι)
      (yoneda.map i ≫ j)
      (homOfStrongTrans (X := yoneda.obj T0) (Y := M.obj) (p0.vcomp π)))
    (f : globalFunctions (yoneda.obj D))
    (hinv : ∀ (T : Scheme.{u}) (a b : T ⟶ D),
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((ofPresheafHom (yoneda.map (a ≫ ι))).vcomp
          (show (ofAlgSpace (AlgSpace.ofScheme.obj T0)).toSchPseudofunctor.StrongTrans
            W.W.toStack.toSchPseudofunctor from p0))
        ((ofPresheafHom (yoneda.map (b ≫ ι))).vcomp
          (show (ofAlgSpace (AlgSpace.ofScheme.obj T0)).toSchPseudofunctor.StrongTrans
            W.W.toStack.toSchPseudofunctor from p0))) →
      globalFunctionsMap (yoneda.map a) f = globalFunctionsMap (yoneda.map b) f) :
    ∃ s : globalFunctions (yoneda.obj U.1),
      globalFunctionsMap (yoneda.map q) s = f := by
  -- Pulling a global section back along a composite, and `appTop` as `Γ.map`.
  have happTop_comp : ∀ {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (t : Γ(Z, ⊤)),
      (f ≫ g).appTop t = f.appTop (g.appTop t) := by
    intro X Y Z f g t
    rw [AlgebraicGeometry.Scheme.Hom.comp_appTop]
    rfl
  -- Evaluation of a pulled-back global function is the scheme pullback of its value.
  have key : ∀ {X Y : Scheme.{u}} (c : X ⟶ Y) (s : globalFunctions (yoneda.obj Y)),
      representedGlobalSectionsEvaluation X (globalFunctionsMap (yoneda.map c) s) =
        c.appTop (representedGlobalSectionsEvaluation Y s) := by
    intro X Y c s
    rw [representedGlobalSectionsEvaluation_apply, globalFunctionsMap_apply_val,
      representedGlobalSectionsEvaluation_apply]
    show s.1 ((yoneda.obj Y).elementsMk (op X) c) =
      Scheme.Γ.map c.op (s.1 ((yoneda.obj Y).elementsMk (op Y) (𝟙 Y)))
    exact (s.2 (j := (yoneda.obj Y).elementsMk (op Y) (𝟙 Y))
      (j' := (yoneda.obj Y).elementsMk (op X) c)
      { hom := c.op, map_val := by simp }).symm
  -- The map `U ⟶ M` of algebraic spaces and its open-immersion property.
  let kU : AlgSpace.ofScheme.obj U.1 ⟶ M := ObjectProperty.homMk (yoneda.map i ≫ j)
  have hkUhom : kU.hom = yoneda.map i ≫ j := rfl
  have hkU : (@IsOpenImmersion).presheaf kU.hom := by
    rw [hkUhom]
    apply CategoryTheory.MorphismProperty.comp_mem
    · exact CategoryTheory.MorphismProperty.relative_map_iff.mpr inferInstance
    · exact hj
  -- Read `f` as a morphism to the affine line over the terminal scheme.
  let S0 : Scheme.{u} := ⊤_ Scheme.{u}
  let ι1 : ULift.{u} (Fin 1) := ⟨0⟩
  let A1 : Scheme.{u} := AlgebraicGeometry.AffineSpace (ULift.{u} (Fin 1)) S0
  let A1alg : AlgSpace.{u} := AlgSpace.ofScheme.obj A1
  let fΓ : Γ(D, ⊤) := representedGlobalSectionsEvaluation D f
  let mmD : D ⟶ A1 :=
    ((AlgebraicGeometry.AffineSpace.homOverEquiv S0).symm (fun _ => fΓ)).1
  have hmmDcoord : ∀ i : ULift.{u} (Fin 1),
      mmD.appTop (AlgebraicGeometry.AffineSpace.coord S0 i) = fΓ := by
    intro i
    have h1 : mmD = AlgebraicGeometry.AffineSpace.homOfVector (D ↘ S0) (fun _ => fΓ) :=
      AlgebraicGeometry.AffineSpace.homOverEquiv_symm_apply_coe S0 _
    rw [h1]
    exact AlgebraicGeometry.AffineSpace.homOfVector_appTop_coord _ _ i
  let gD : yoneda.obj D ⟶ A1alg.obj := yoneda.map mmD
  -- Invariance of `f`, translated to invariance of the map to the affine line.
  have hinv_g : ∀ (T : Scheme.{u}) (a b : T ⟶ D),
      Nonempty (Pseudofunctor.StrongTrans.Modification
        ((ofPresheafHom (yoneda.map (a ≫ ι))).vcomp
          (show (ofAlgSpace (AlgSpace.ofScheme.obj T0)).toSchPseudofunctor.StrongTrans
            W.W.toStack.toSchPseudofunctor from p0))
        ((ofPresheafHom (yoneda.map (b ≫ ι))).vcomp
          (show (ofAlgSpace (AlgSpace.ofScheme.obj T0)).toSchPseudofunctor.StrongTrans
            W.W.toStack.toSchPseudofunctor from p0))) →
      a ≫ q = b ≫ q →
      yoneda.map a ≫ gD = yoneda.map b ≫ gD := by
    intro T a b hab _hq
    have hfab := hinv T a b hab
    have hcoord : ∀ i : ULift.{u} (Fin 1),
        (a ≫ mmD).appTop (AlgebraicGeometry.AffineSpace.coord S0 i) =
          (b ≫ mmD).appTop (AlgebraicGeometry.AffineSpace.coord S0 i) := by
      intro i
      rw [happTop_comp, happTop_comp, hmmDcoord i, ← key a f, ← key b f, hfab]
    have hmap : a ≫ mmD = b ≫ mmD := by
      have h := (AlgebraicGeometry.AffineSpace.homOverEquiv S0).injective
        (a₁ := ⟨a ≫ mmD, inferInstance⟩) (a₂ := ⟨b ≫ mmD, inferInstance⟩) (by
          funext i
          show (a ≫ mmD).appTop (AlgebraicGeometry.AffineSpace.coord S0 i) =
            (b ≫ mmD).appTop (AlgebraicGeometry.AffineSpace.coord S0 i)
          exact hcoord i)
      exact congrArg Subtype.val h
    show yoneda.map a ≫ yoneda.map mmD = yoneda.map b ≫ yoneda.map mmD
    rw [← yoneda.map_comp, ← yoneda.map_comp, hmap]
  -- Descend to the open substack `W ×_M U`, then factor through `U` by coarse restriction.
  obtain ⟨pD, ψ, hpDsnd, hψ⟩ :=
    coarsePair_allRegularGerms_mapSurjective_representativeDescent_atlasDescent_invariantDescent_descentToOpen
      X W.W M π V j U.1 i T0 D p0 hEt0 hSurj0 ι q hpb A1alg gD hinv_g
  obtain ⟨φ, hφmod, -⟩ :=
    coarsePair_allRegularGerms_mapSurjective_representativeDescent_atlasDescent_invariantDescent_coarseRestrict
      hDM hSep hFT π hc kU hkU A1alg ψ
  obtain ⟨m⟩ := hφmod
  -- Precompose the factorization with the canonical map `h_D ⟶ W ×_M U`.
  have hpres : yoneda.map q ≫ φ.hom = gD := by
    obtain ⟨msnd⟩ := hpDsnd
    ext ⟨T⟩ x
    let xD : (schemeStack D).toSchPseudofunctor.obj ⟨op T⟩ := ⟨⟨x⟩⟩
    have hA : pt (AlgSpace.ofScheme.obj U.1).obj
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π
          (show StackInGroupoids.Hom (ofAlgSpace (AlgSpace.ofScheme.obj U.1)) (ofAlgSpace M)
            from ofPresheafHom (yoneda.map i ≫ j))).app ⟨op T⟩).toFunctor.obj
          ((pD.app ⟨op T⟩).toFunctor.obj xD)) = x ≫ q := by
      have h := hom_eq (AlgSpace.ofScheme.obj U.1).obj ((msnd.app ⟨op T⟩).toNatTrans.app xD)
      exact h
    have hA' : pt (AlgSpace.ofScheme.obj U.1).obj
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π
          (show StackInGroupoids.Hom (ofAlgSpace (AlgSpace.ofScheme.obj U.1)) (ofAlgSpace M)
            from ofPresheafHom kU.hom)).app ⟨op T⟩).toFunctor.obj
          ((pD.app ⟨op T⟩).toFunctor.obj xD)) = x ≫ q := hA
    have hB : pt A1alg.obj
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π
          (show StackInGroupoids.Hom (ofAlgSpace (AlgSpace.ofScheme.obj U.1)) (ofAlgSpace M)
            from ofPresheafHom kU.hom)).vcomp (ofPresheafHom φ.hom)).app ⟨op T⟩ |>.toFunctor.obj
          ((pD.app ⟨op T⟩).toFunctor.obj xD)) =
        φ.hom.app (op T) (x ≫ q) := by
      show φ.hom.app (op T) (pt (AlgSpace.ofScheme.obj U.1).obj
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π
          (show StackInGroupoids.Hom (ofAlgSpace (AlgSpace.ofScheme.obj U.1)) (ofAlgSpace M)
            from ofPresheafHom kU.hom)).app ⟨op T⟩).toFunctor.obj
          ((pD.app ⟨op T⟩).toFunctor.obj xD))) = φ.hom.app (op T) (x ≫ q)
      rw [hA']
    have hC : pt A1alg.obj
        (((TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} π
          (show StackInGroupoids.Hom (ofAlgSpace (AlgSpace.ofScheme.obj U.1)) (ofAlgSpace M)
            from ofPresheafHom kU.hom)).vcomp (ofPresheafHom φ.hom)).app ⟨op T⟩ |>.toFunctor.obj
          ((pD.app ⟨op T⟩).toFunctor.obj xD)) =
        pt A1alg.obj ((ψ.app ⟨op T⟩).toFunctor.obj ((pD.app ⟨op T⟩).toFunctor.obj xD)) :=
      hom_eq A1alg.obj ((m.app ⟨op T⟩).toNatTrans.app _)
    have hD : pt A1alg.obj ((ψ.app ⟨op T⟩).toFunctor.obj ((pD.app ⟨op T⟩).toFunctor.obj xD)) =
        gD.app (op T) x := by
      have h := congrArg (fun η => pt A1alg.obj ((η.app ⟨op T⟩).toFunctor.obj xD)) hψ
      exact h
    show φ.hom.app (op T) (x ≫ q) = gD.app (op T) x
    rw [← hB, hC, hD]
  let mU : U.1 ⟶ A1 := yoneda.preimage φ.hom
  have hmU : yoneda.map mU = φ.hom := yoneda.map_preimage _
  have hcomp : q ≫ mU = mmD := by
    apply CategoryTheory.yoneda.map_injective
    rw [yoneda.map_comp, hmU]
    exact hpres
  refine ⟨(representedGlobalSectionsEvaluation U.1).symm
    (mU.appTop (AlgebraicGeometry.AffineSpace.coord S0 ι1)), ?_⟩
  apply EquivLike.injective (representedGlobalSectionsEvaluation D)
  rw [key, RingEquiv.apply_symm_apply, ← happTop_comp, hcomp, hmmDcoord ι1]

end HodgeAtoms.Stack
