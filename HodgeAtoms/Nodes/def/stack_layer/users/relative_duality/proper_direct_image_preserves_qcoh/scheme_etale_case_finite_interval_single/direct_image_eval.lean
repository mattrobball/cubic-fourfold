module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_functor.api
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_etale_ring_equiv
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Defs
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image
public import StacksFrontier.RingTheory.ModuleBaseChangePushout
public import StacksFrontier.AlgebraicGeometry.TwistBaseChange.DegreewiseIso
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.section_pair_cartesian_hom_equiv
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.proper_direct_image_preserves_qcoh.of_scheme_charts.chart_actions.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image.api.map_app
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api.representedGlobalSectionsEvaluation_transport

public noncomputable section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack
universe u

/-- Base change along a pushout square of rings, transported to semilinearly identified modules. -/
theorem isBaseChange_of_pushout_semilinear
    {R R' S S' P₀ P₁ N₀ N₁ : Type*} [CommRing R] [CommRing R'] [CommRing S] [CommRing S']
    [Algebra R R'] [Algebra S S'] [Algebra R S] [Algebra R' S'] [Algebra R S']
    [IsScalarTower R S S'] [IsScalarTower R R' S'] [Algebra.IsPushout R S R' S']
    [AddCommGroup P₀] [AddCommGroup P₁] [AddCommGroup N₀] [AddCommGroup N₁]
    [Module R P₀] [Module R P₁] [Module R' P₁] [IsScalarTower R R' P₁]
    [Module S N₀] [Module S N₁] [Module S' N₁] [IsScalarTower S S' N₁]
    (p : P₀ →ₗ[R] P₁) (n : N₀ →ₗ[S] N₁) (hn : IsBaseChange S' n)
    (E₀ : P₀ ≃+ N₀) (hE₀ : ∀ (r : R) x, E₀ (r • x) = algebraMap R S r • E₀ x)
    (E₁ : P₁ ≃+ N₁) (hE₁ : ∀ (r : R') x, E₁ (r • x) = algebraMap R' S' r • E₁ x)
    (hcomm : ∀ x, E₁ (p x) = n (E₀ x)) : IsBaseChange R' p := by
  letI : Module R N₀ := Module.compHom _ (algebraMap R S)
  letI : Module R' N₁ := Module.compHom _ (algebraMap R' S')
  letI : Module R N₁ := Module.compHom _ (algebraMap R S')
  haveI : IsScalarTower R S N₀ := ⟨fun r s x => by
    change (r • s) • x = algebraMap R S r • s • x
    rw [Algebra.smul_def, mul_smul]⟩
  haveI : IsScalarTower R' S' N₁ := ⟨fun r s x => by
    change (r • s) • x = algebraMap R' S' r • s • x
    rw [Algebra.smul_def, mul_smul]⟩
  haveI : IsScalarTower R S' N₁ := ⟨fun r s x => by
    change (r • s) • x = algebraMap R S' r • s • x
    rw [Algebra.smul_def, mul_smul]⟩
  haveI : IsScalarTower R S N₁ := ⟨fun r s x => by
    change (r • s) • x = algebraMap R S' r • s • x
    rw [Algebra.smul_def, ← algebraMap_smul S' (algebraMap R S r * s) x, map_mul, mul_smul,
      ← IsScalarTower.algebraMap_apply R S S', algebraMap_smul S' s x]⟩
  haveI : IsScalarTower R R' N₁ := ⟨fun r s x => by
    change algebraMap R' S' (r • s) • x = algebraMap R S' r • algebraMap R' S' s • x
    rw [Algebra.smul_def, map_mul, mul_smul, ← IsScalarTower.algebraMap_apply R R' S']⟩
  have h := Stacks.Algebra.IsPushout.isBaseChange_restrictScalars (R := R) (R' := R') n hn
  refine Stacks.AlgebraicGeometry.TwistBaseChange.isBaseChange_of_ringEquiv
    (RingEquiv.refl R) (RingEquiv.refl R') (fun _ => rfl) E₀.symm (fun r x => ?_)
    E₁.symm (fun r x => ?_) (fun x => ?_) h
  · apply E₀.injective
    rw [RingEquiv.refl_apply, hE₀, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    rfl
  · apply E₁.injective
    rw [RingEquiv.refl_apply, hE₁, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    rfl
  · apply E₁.injective
    rw [hcomm, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    rfl

/-- A pushout square of commutative rings moves along ring isomorphisms of its four corners,
which may live in other universes. -/
theorem isPushout_of_ringEquivs {A B C D A' B' C' D' : Type*}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [CommRing A'] [CommRing B'] [CommRing C'] [CommRing D']
    [Algebra A B] [Algebra A C] [Algebra B D] [Algebra C D] [Algebra A D]
    [IsScalarTower A B D] [IsScalarTower A C D]
    [Algebra A' B'] [Algebra A' C'] [Algebra B' D'] [Algebra C' D'] [Algebra A' D']
    [IsScalarTower A' B' D'] [IsScalarTower A' C' D']
    (eA : A ≃+* A') (eB : B ≃+* B') (eC : C ≃+* C') (eD : D ≃+* D')
    (hAB : ∀ a, algebraMap A' B' (eA a) = eB (algebraMap A B a))
    (hAC : ∀ a, algebraMap A' C' (eA a) = eC (algebraMap A C a))
    (hBD : ∀ b, algebraMap B' D' (eB b) = eD (algebraMap B D b))
    (hCD : ∀ c, algebraMap C' D' (eC c) = eD (algebraMap C D c))
    (h : Algebra.IsPushout A B C D) : Algebra.IsPushout A' B' C' D' :=
  ⟨Stacks.AlgebraicGeometry.TwistBaseChange.isBaseChange_of_ringEquiv
    (f := (IsScalarTower.toAlgHom A C D).toLinearMap)
    (f' := (IsScalarTower.toAlgHom A' C' D').toLinearMap) eA eB hAB
    eC.toAddEquiv (fun a c => by
      change eC (a • c) = eA a • eC c
      rw [Algebra.smul_def, map_mul, Algebra.smul_def, hAC])
    eD.toAddEquiv (fun b x => by
      change eD (b • x) = eB b • eD x
      rw [Algebra.smul_def, map_mul, Algebra.smul_def, hBD])
    (fun c => hCD c) h.out⟩

section Eval

variable {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
  (hS : IsDeligneMumford S) (hX : IsDeligneMumford X)

/-- Evaluation of a section of the module direct image at a section pair. -/
def directImageEval (V : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hS hX).obj (op U))
    (M : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (x : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)).obj M).val.obj
      (op V)) : M.val.obj (op U) :=
  (show (sectionPairFunctor f hS hX).obj V ⟶
    (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u+1})).obj M
      from x).hom.app (op U) s

theorem directImageEval_bijective (V : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hS hX).obj (op U))
    (hcart : ∀ W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      Function.Bijective (fun a : W ⟶ U => (sectionPairPresheaf f V hS hX).map a.op s))
    (M : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :
    Function.Bijective (directImageEval f hS hX V U s M) := by
  obtain ⟨e, he⟩ := sectionPair_cartesian_homEquiv f hS hX V U s hcart
    ((SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u+1})).obj M)
  have h : directImageEval f hS hX V U s M = fun x => e x := funext fun x => (he x).symm
  rw [h]
  exact e.bijective

theorem directImageEval_add (V : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hS hX).obj (op U))
    (M : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (x y : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)).obj M).val.obj
      (op V)) :
    directImageEval f hS hX V U s M (x + y) =
      directImageEval f hS hX V U s M x + directImageEval f hS hX V U s M y :=
  (chartPair_moduleOperations f hS hX V U s M).1 x y

theorem directImageEval_smul (V : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hS hX).obj (op U))
    (M : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (r : globalFunctions V.V.obj)
    (x : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)).obj M).val.obj
      (op V)) :
    directImageEval f hS hX V U s M
      ((show (ringCatSheaf (structureSheafCommRing S.toSchPseudofunctor)).obj.obj (op V)
        from (toSheafify (etaleTopology S.toSchPseudofunctor)
          (structurePresheaf S.toSchPseudofunctor)).app (op V) r) • x) =
      (show (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)).obj.obj (op U)
        from (toSheafify (etaleTopology X.toSchPseudofunctor)
          (structurePresheaf X.toSchPseudofunctor)).app (op U)
            (globalFunctionsMap s.1.hom r)) • directImageEval f hS hX V U s M x :=
  (chartPair_moduleOperations f hS hX V U s M).2 r x

theorem directImageEval_map (V : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hS hX).obj (op U))
    {M N : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (c : M ⟶ N)
    (x : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)).obj M).val.obj
      (op V)) :
    directImageEval f hS hX V U s N
      (((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)).map c).val.app
        (op V) x) = c.val.app (op U) (directImageEval f hS hX V U s M x) :=
  congrArg (fun z : (sectionPairFunctor f hS hX).obj V ⟶
      (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u+1})).obj N =>
        z.hom.app (op U) s)
    (Sheaf.moduleDirectImage_map_app (inducedEtaleRingedToposMorphism f hS hX) c (op V) x)

theorem directImageEval_restrict {V V' : AlgebraicSpaceEtaleObject S.toSchPseudofunctor}
    {U U' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    (s : (sectionPairPresheaf f V hS hX).obj (op U))
    (s' : (sectionPairPresheaf f V' hS hX).obj (op U'))
    (a : V' ⟶ V) (b : U' ⟶ U)
    (hab : ((sectionPairFunctor f hS hX).map a).hom.app (op U') s' =
      (sectionPairPresheaf f V hS hX).map b.op s)
    (M : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (x : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)).obj M).val.obj
      (op V)) :
    directImageEval f hS hX V' U' s' M
      (((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)).obj M).val.map
        a.op x) = M.val.map b.op (directImageEval f hS hX V U s M x) := by
  let z : (sectionPairFunctor f hS hX).obj V ⟶
    (SheafOfModules.toSheaf _ ⋙ sheafCompose _ (forget AddCommGrpCat.{u+1})).obj M := x
  exact (congrArg (z.hom.app (op U')) hab).trans
    (ConcreteCategory.congr_hom (z.hom.naturality b.op) s)

/-- A map that is surjective over the chart of a cartesian section pair stays surjective after
direct image. -/
theorem moduleDirectImage_map_surjective (V : AlgebraicSpaceEtaleObject S.toSchPseudofunctor)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (s : (sectionPairPresheaf f V hS hX).obj (op U))
    (hcart : ∀ W : AlgebraicSpaceEtaleObject X.toSchPseudofunctor,
      Function.Bijective (fun a : W ⟶ U => (sectionPairPresheaf f V hS hX).map a.op s))
    {M N : SheafOfModules.{u+1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (c : M ⟶ N) (h : Function.Surjective (c.val.app (op U))) :
    Function.Surjective
      (((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism f hS hX)).map c).val.app
        (op V)) := by
  intro y
  obtain ⟨x₂, hx₂⟩ := h (directImageEval f hS hX V U s N y)
  obtain ⟨x, hx⟩ := (directImageEval_bijective f hS hX V U s hcart M).2 x₂
  refine ⟨x, (directImageEval_bijective f hS hX V U s hcart N).1 ?_⟩
  exact (directImageEval_map f hS hX V U s c x).trans ((congrArg _ hx).trans hx₂)

end Eval

section Scheme

open AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

/-- Scalars through evaluation at a scheme section pair: pull the function back along `q`. -/
theorem directImageEval_smul_scheme {Y T P S : Scheme.{u}} (g : Y ⟶ T) (p : P ⟶ Y) [Etale p]
    (e : S ⟶ T) [Etale e] (q : P ⟶ S)
    (s : (sectionPairPresheaf (schemeStackMap g) (schemeEtaleObj T e)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y)).obj
        (op (schemeEtaleObj Y p)))
    (hs : s.1 = AlgSpace.ofScheme.map q)
    (M : SheafOfModules.{u+1}
      (ringCatSheaf (structureSheafCommRing (schemeStack Y).toSchPseudofunctor)))
    (r : Γ(S, ⊤))
    (x : ((Sheaf.moduleDirectImage (inducedEtaleRingedToposMorphism (schemeStackMap g)
      (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y))).obj M).val.obj
        (op (schemeEtaleObj T e))) :
    directImageEval (schemeStackMap g) (schemeStack_isDeligneMumford T)
      (schemeStack_isDeligneMumford Y) (schemeEtaleObj T e) (schemeEtaleObj Y p) s M
      ((show (ringCatSheaf (structureSheafCommRing
        (schemeStack T).toSchPseudofunctor)).obj.obj (op (schemeEtaleObj T e))
          from schemeEtaleRingEquiv T e r) • x) =
      (show (ringCatSheaf (structureSheafCommRing
        (schemeStack Y).toSchPseudofunctor)).obj.obj (op (schemeEtaleObj Y p))
          from schemeEtaleRingEquiv Y p (q.appTop r)) •
        directImageEval (schemeStackMap g) (schemeStack_isDeligneMumford T)
          (schemeStack_isDeligneMumford Y) (schemeEtaleObj T e) (schemeEtaleObj Y p) s M x := by
  have hq : s.1.hom = yoneda.map q := by
    rw [hs]
    exact AlgSpace.ofScheme_map_hom q
  have h := directImageEval_smul (schemeStackMap g) (schemeStack_isDeligneMumford T)
    (schemeStack_isDeligneMumford Y) (schemeEtaleObj T e) (schemeEtaleObj Y p) s M
    ((representedGlobalSectionsEvaluation S).symm r) x
  rw [hq] at h
  rw [schemeEtaleRingEquiv_apply, schemeEtaleRingEquiv_apply]
  refine h.trans ?_
  exact congrArg (fun z => (show (ringCatSheaf (structureSheafCommRing
      (schemeStack Y).toSchPseudofunctor)).obj.obj (op (schemeEtaleObj Y p)) from
        (toSheafify (etaleTopology (schemeStack Y).toSchPseudofunctor)
          (structurePresheaf (schemeStack Y).toSchPseudofunctor)).app
            (op (schemeEtaleObj Y p)) z) • directImageEval (schemeStackMap g)
              (schemeStack_isDeligneMumford T) (schemeStack_isDeligneMumford Y)
                (schemeEtaleObj T e) (schemeEtaleObj Y p) s M x)
    (representedGlobalSectionsEvaluation_transport S P q r)

/-- Restriction of functions between scheme charts is pullback of functions. -/
theorem schemeEtaleRingEquiv_restrict {T U U' : Scheme.{u}} {v' : U' ⟶ T} {v : U ⟶ T}
    [Etale v'] [Etale v] (a : schemeEtaleObj T v' ⟶ schemeEtaleObj T v) (h : U' ⟶ U)
    (ha : a.φ = AlgSpace.ofScheme.map h) (r : Γ(U, ⊤)) :
    (structureSheafCommRing (schemeStack T).toSchPseudofunctor).obj.map a.op
        (schemeEtaleRingEquiv T v r) = schemeEtaleRingEquiv T v' (h.appTop r) := by
  have hφ : a.φ.hom = yoneda.map h := by
    rw [ha]
    exact AlgSpace.ofScheme_map_hom h
  let η := toSheafify (etaleTopology (schemeStack T).toSchPseudofunctor)
    (structurePresheaf (schemeStack T).toSchPseudofunctor)
  rw [schemeEtaleRingEquiv_apply, schemeEtaleRingEquiv_apply]
  have hnat := ConcreteCategory.congr_hom (η.naturality a.op)
    ((representedGlobalSectionsEvaluation U).symm r)
  refine hnat.symm.trans (congrArg (η.app (op (schemeEtaleObj T v'))) ?_)
  refine Eq.trans ?_ (representedGlobalSectionsEvaluation_transport U U' h r)
  exact congrArg (fun k => globalFunctionsMap k ((representedGlobalSectionsEvaluation U).symm r)) hφ

end Scheme

end HodgeAtoms.Stack
