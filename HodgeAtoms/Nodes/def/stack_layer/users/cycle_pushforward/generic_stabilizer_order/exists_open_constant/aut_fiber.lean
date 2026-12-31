module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api
import Mathlib.CategoryTheory.Limits.Types.Equalizers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.isom_space

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack.IntegralSubstack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- A scheme representing a self-isomorphism space has fibers over `S ⟶ T` equal to the
automorphism sets of the corresponding `S`-objects, for every scheme `S`. -/
@[blueprint "def.stack_layer.users.cycle_pushforward.generic_stabilizer_order.exists_open_constant.inertia_scheme.aut_fiber"]
theorem inertia_aut_fiber {G : SchPseudofunctor.{u}} {T : Scheme.{u}}
    (a : (schemeStack T).toSchPseudofunctor.StrongTrans G) (R : SpaceRep a a)
    (I : Scheme.{u}) (p : I ⟶ T) (e : yoneda.obj I ≅ R.isomSpace)
    (_hbase : e.hom ≫ R.isomToBase = yoneda.map p) :
    ∀ (S : Scheme.{u}) (g : S ⟶ T),
      Nonempty (Aut ((a.app ⟨op S⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨g⟩⟩)) ≃
        {σ : S ⟶ I // σ ≫ p = g}) := by
  intro S g
  classical
  -- The structure map evaluates on an `isomSpace`-point as the equalizer inclusion followed by
  -- the projection to `h_T`.
  have hisomToBase : ∀ x : R.isomSpace.obj (op S),
      R.isomToBase.app (op S) x =
        R.toBase.app (op S) ((equalizer.ι R.toSource R.toBase).app (op S) x) := by
    intro x
    have h1 := ConcreteCategory.congr_hom (CC := fun X => X)
      (congrArg (fun φ : R.isomSpace ⟶ yoneda.obj T => φ.app (op S))
        (SpaceRep.isomToBase_eq R)) x
    refine h1.trans ?_
    exact CategoryTheory.comp_apply (f := (equalizer.ι R.toSource R.toBase).app (op S))
      (g := R.toBase.app (op S)) x
  -- Step A: `I`-points over `g` correspond to `isomSpace`-points over `g`.
  have hStepA : {σ : S ⟶ I // σ ≫ p = g} ≃
      {x : R.isomSpace.obj (op S) // R.isomToBase.app (op S) x = g} := by
    have hfwd : ∀ σ : S ⟶ I,
        R.isomToBase.app (op S) (e.hom.app (op S) σ) = σ ≫ p := by
      intro σ
      have h1 := ConcreteCategory.congr_hom (CC := fun X => X)
        (NatTrans.congr_app _hbase (op S)) σ
      rw [NatTrans.comp_app, CategoryTheory.comp_apply] at h1
      exact h1.trans rfl
    have hhominv : ∀ σ : S ⟶ I,
        e.inv.app (op S) (e.hom.app (op S) σ) = σ := by
      intro σ
      have h1 := ConcreteCategory.congr_hom (CC := fun X => X)
        (NatTrans.congr_app e.hom_inv_id (op S)) σ
      rw [NatTrans.comp_app, CategoryTheory.comp_apply, NatTrans.id_app,
        CategoryTheory.id_apply] at h1
      exact h1
    have hbwd : ∀ x : R.isomSpace.obj (op S),
        e.hom.app (op S) (e.inv.app (op S) x) = x := by
      intro x
      have h1 := ConcreteCategory.congr_hom (CC := fun X => X)
        (NatTrans.congr_app e.inv_hom_id (op S)) x
      rw [NatTrans.comp_app, CategoryTheory.comp_apply, NatTrans.id_app,
        CategoryTheory.id_apply] at h1
      exact h1
    refine ⟨fun σ => ⟨e.hom.app (op S) σ.1, (hfwd σ.1).trans σ.2⟩, fun x => ?_, ?_, ?_⟩
    · refine ⟨e.inv.app (op S) x.1, ?_⟩
      calc e.inv.app (op S) x.1 ≫ p
          = R.isomToBase.app (op S) (e.hom.app (op S) (e.inv.app (op S) x.1)) := (hfwd _).symm
        _ = R.isomToBase.app (op S) x.1 := by rw [hbwd]
        _ = g := x.2
    · exact fun σ => Subtype.ext (hhominv σ.1)
    · exact fun x => Subtype.ext (hbwd x.1)
  -- Step B: `isomSpace`-points over `g` are `R.space`-points equalized at `g`.
  have hStepB : {x : R.isomSpace.obj (op S) // R.isomToBase.app (op S) x = g} ≃
      {y : R.space.obj (op S) //
        R.toSource.app (op S) y = g ∧ R.toBase.app (op S) y = g} := by
    -- transport the point type to the equalizer and the condition to the composite
    have hStepB0 : {x : R.isomSpace.obj (op S) // R.isomToBase.app (op S) x = g} ≃
        {x : (equalizer R.toSource R.toBase).obj (op S) //
          R.toBase.app (op S) ((equalizer.ι R.toSource R.toBase).app (op S) x) = g} :=
      Equiv.subtypeEquiv (Equiv.refl _) fun x =>
        ⟨fun h => (hisomToBase x).symm.trans h, fun h => (hisomToBase x).trans h⟩
    have hmain : {x : (equalizer R.toSource R.toBase).obj (op S) //
        R.toBase.app (op S) ((equalizer.ι R.toSource R.toBase).app (op S) x) = g} ≃
        {y : R.space.obj (op S) //
          R.toSource.app (op S) y = g ∧ R.toBase.app (op S) y = g} := by
      haveI hEv : PreservesLimit (parallelPair R.toSource R.toBase)
          ((evaluation (Scheme.{u}ᵒᵖ) (Type u)).obj (op S)) := inferInstance
      have hcond : ∀ x : (equalizer R.toSource R.toBase).obj (op S),
          R.toSource.app (op S) ((equalizer.ι R.toSource R.toBase).app (op S) x) =
            R.toBase.app (op S) ((equalizer.ι R.toSource R.toBase).app (op S) x) := by
        intro x
        have h := ConcreteCategory.congr_hom (CC := fun X => X)
          (NatTrans.congr_app (equalizer.condition R.toSource R.toBase) (op S)) x
        rw [NatTrans.comp_app, CategoryTheory.comp_apply] at h
        exact h
      have eIsoHom : ∀ z : (equalizer R.toSource R.toBase).obj (op S),
          (Types.equalizerIso (R.toSource.app (op S)) (R.toBase.app (op S))).hom
            ((PreservesEqualizer.iso ((evaluation (Scheme.{u}ᵒᵖ) (Type u)).obj (op S))
              R.toSource R.toBase).hom z) =
            ⟨(equalizer.ι R.toSource R.toBase).app (op S) z, hcond z⟩ := by
        intro z
        refine Subtype.ext ?_
        have h1 : (PreservesEqualizer.iso ((evaluation (Scheme.{u}ᵒᵖ) (Type u)).obj (op S))
              R.toSource R.toBase).hom ≫
            equalizer.ι (((evaluation (Scheme.{u}ᵒᵖ) (Type u)).obj (op S)).map R.toSource)
              (((evaluation (Scheme.{u}ᵒᵖ) (Type u)).obj (op S)).map R.toBase) =
            ((evaluation (Scheme.{u}ᵒᵖ) (Type u)).obj (op S)).map
              (equalizer.ι R.toSource R.toBase) := by
          rw [PreservesEqualizer.iso_hom]
          exact equalizerComparison_comp_π R.toSource R.toBase _
        have h2 := ConcreteCategory.congr_hom (CC := fun X => X) h1 z
        rw [CategoryTheory.comp_apply] at h2
        have hEvMap := ConcreteCategory.congr_hom (CC := fun X => X)
          (evaluation_obj_map (C := Scheme.{u}ᵒᵖ) (D := Type u) (X := op S)
            (equalizer.ι R.toSource R.toBase)) z
        have h3 := ConcreteCategory.congr_hom (CC := fun X => X)
          (Types.equalizerIso_hom_comp_subtype (R.toSource.app (op S))
            (R.toBase.app (op S)))
          ((PreservesEqualizer.iso ((evaluation (Scheme.{u}ᵒᵖ) (Type u)).obj (op S))
              R.toSource R.toBase).hom z)
        rw [CategoryTheory.comp_apply] at h3
        exact h3.trans (h2.trans hEvMap)
      have eIsoInv : ∀ y : {y : R.space.obj (op S) //
            R.toSource.app (op S) y = R.toBase.app (op S) y},
          (equalizer.ι R.toSource R.toBase).app (op S)
            ((PreservesEqualizer.iso ((evaluation (Scheme.{u}ᵒᵖ) (Type u)).obj (op S))
              R.toSource R.toBase).inv
              ((Types.equalizerIso (R.toSource.app (op S)) (R.toBase.app (op S))).inv y)) =
            y.1 := by
        intro y
        have h1 := ConcreteCategory.congr_hom (CC := fun X => X)
          (PreservesEqualizer.iso_inv_ι ((evaluation (Scheme.{u}ᵒᵖ) (Type u)).obj (op S))
            R.toSource R.toBase)
          ((Types.equalizerIso (R.toSource.app (op S)) (R.toBase.app (op S))).inv y)
        rw [CategoryTheory.comp_apply] at h1
        have hEvMap := ConcreteCategory.congr_hom (CC := fun X => X)
          (evaluation_obj_map (C := Scheme.{u}ᵒᵖ) (D := Type u) (X := op S)
            (equalizer.ι R.toSource R.toBase))
          ((PreservesEqualizer.iso ((evaluation (Scheme.{u}ᵒᵖ) (Type u)).obj (op S))
              R.toSource R.toBase).inv
            ((Types.equalizerIso (R.toSource.app (op S)) (R.toBase.app (op S))).inv y))
        have h2 := ConcreteCategory.congr_hom (CC := fun X => X)
          (Types.equalizerIso_inv_comp_ι (R.toSource.app (op S)) (R.toBase.app (op S))) y
        rw [CategoryTheory.comp_apply] at h2
        exact (hEvMap.symm.trans h1).trans h2
      have hsurj : ∀ (z : (equalizer R.toSource R.toBase).obj (op S))
          (q : R.toSource.app (op S) ((equalizer.ι R.toSource R.toBase).app (op S) z) =
                R.toBase.app (op S) ((equalizer.ι R.toSource R.toBase).app (op S) z)),
          (PreservesEqualizer.iso ((evaluation (Scheme.{u}ᵒᵖ) (Type u)).obj (op S))
              R.toSource R.toBase).inv
            ((Types.equalizerIso (R.toSource.app (op S)) (R.toBase.app (op S))).inv
              (⟨(equalizer.ι R.toSource R.toBase).app (op S) z, q⟩ :
                {y : R.space.obj (op S) //
                  R.toSource.app (op S) y = R.toBase.app (op S) y})) = z := by
        intro z q
        have h1 : (⟨(equalizer.ι R.toSource R.toBase).app (op S) z, q⟩ :
            {y : R.space.obj (op S) //
              R.toSource.app (op S) y = R.toBase.app (op S) y})
            = ⟨(equalizer.ι R.toSource R.toBase).app (op S) z, hcond z⟩ := Subtype.ext rfl
        rw [h1, ← eIsoHom z]
        have h2 := ConcreteCategory.congr_hom (CC := fun X => X)
          (Types.equalizerIso (R.toSource.app (op S)) (R.toBase.app (op S))).hom_inv_id
          ((PreservesEqualizer.iso ((evaluation (Scheme.{u}ᵒᵖ) (Type u)).obj (op S))
              R.toSource R.toBase).hom z)
        rw [CategoryTheory.comp_apply, CategoryTheory.id_apply] at h2
        rw [h2]
        have h3 := ConcreteCategory.congr_hom (CC := fun X => X)
          (PreservesEqualizer.iso ((evaluation (Scheme.{u}ᵒᵖ) (Type u)).obj (op S))
            R.toSource R.toBase).hom_inv_id z
        rw [CategoryTheory.comp_apply, CategoryTheory.id_apply] at h3
        exact h3
      refine ⟨fun x => ⟨(equalizer.ι R.toSource R.toBase).app (op S) x.1,
        (hcond x.1).trans x.2, x.2⟩,
        fun y => ⟨(PreservesEqualizer.iso ((evaluation (Scheme.{u}ᵒᵖ) (Type u)).obj (op S))
            R.toSource R.toBase).inv
          ((Types.equalizerIso (R.toSource.app (op S)) (R.toBase.app (op S))).inv
            ⟨y.1, y.2.1.trans y.2.2.symm⟩), by
          rw [eIsoInv ⟨y.1, y.2.1.trans y.2.2.symm⟩]; exact y.2.2⟩, ?_, ?_⟩
      · rintro ⟨y, hy⟩
        exact Subtype.ext (hsurj y (((hcond y).trans hy).trans hy.symm))
      · rintro ⟨x, hx₁, hx₂⟩
        exact Subtype.ext (eIsoInv ⟨x, hx₁.trans hx₂.symm⟩)
    exact hStepB0.trans hmain
  -- Step C: `R.space`-points equalized at `g` are automorphisms of `a_S(g)`.
  have hStepC : {y : R.space.obj (op S) //
      R.toSource.app (op S) y = g ∧ R.toBase.app (op S) y = g} ≃
      Aut ((a.app ⟨op S⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨g⟩⟩)) := by
    have hsrc : ∀ y : R.space.obj (op S),
        R.toSource.app (op S) y =
          Pseudofunctor.ofPresheaf.objEquiv (op S)
            ((R.equiv (op S)).obj
              (show ULift.{u + 1} (Discrete (R.space.obj (op S))) from ⟨⟨y⟩⟩)).fst :=
      fun y => SpaceRep.toSource_app R (op S) y
    have hbse : ∀ y : R.space.obj (op S),
        R.toBase.app (op S) y =
          Pseudofunctor.ofPresheaf.objEquiv (op S)
            ((R.equiv (op S)).obj
              (show ULift.{u + 1} (Discrete (R.space.obj (op S))) from ⟨⟨y⟩⟩)).snd :=
      fun y => SpaceRep.toBase_app R (op S) y
    -- an isomorphism in the representation fibre forces equality of its endpoints
    have hisoEq : ∀ c c' : CategoricalPullback (a.app ⟨op S⟩).toFunctor
        (a.app ⟨op S⟩).toFunctor, Nonempty (c ≅ c') → c = c' := by
      rintro ⟨f, s, i⟩ ⟨f', s', i'⟩ ⟨u⟩
      have hf : f = f' := Equiv.injective (Pseudofunctor.ofPresheaf.objEquiv (op S))
        (Pseudofunctor.ofPresheaf.eq_of_hom u.hom.fst)
      have hs : s = s' := Equiv.injective (Pseudofunctor.ofPresheaf.objEquiv (op S))
        (Pseudofunctor.ofPresheaf.eq_of_hom u.hom.snd)
      subst hf; subst hs
      have hw := u.hom.w
      haveI hDis : IsDiscrete ((schemeStack T).toSchPseudofunctor.obj ⟨op S⟩) :=
        inferInstanceAs (IsDiscrete ((Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T)).obj ⟨op S⟩))
      rw [Subsingleton.elim (α := f ⟶ f) u.hom.fst (𝟙 f),
        Subsingleton.elim (α := s ⟶ s) u.hom.snd (𝟙 s)] at hw
      simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at hw
      exact congrArg (CategoricalPullback.mk f s) (Iso.ext hw.symm)
    -- Step C1: space-points over `(g, g)` are fibre triples with both projections `⟨⟨g⟩⟩`
    have hC1 : {y : R.space.obj (op S) //
        R.toSource.app (op S) y = g ∧ R.toBase.app (op S) y = g} ≃
        {c : CategoricalPullback (a.app ⟨op S⟩).toFunctor (a.app ⟨op S⟩).toFunctor //
          c.fst = (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨g⟩⟩) ∧
          c.snd = (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨g⟩⟩)} := by
      haveI hEqv : (R.equiv (op S)).IsEquivalence := R.isEquivalence (op S)
      refine ⟨fun y => ⟨(R.equiv (op S)).obj ⟨⟨y.1⟩⟩, ?_, ?_⟩, fun c => ?_, ?_, ?_⟩
      · refine Equiv.injective (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op S)) ?_
        have e1 : Pseudofunctor.ofPresheaf.objEquiv (op S)
            ((R.equiv (op S)).obj ⟨⟨y.1⟩⟩).fst = g := (hsrc y.1).symm.trans y.2.1
        exact e1.trans rfl
      · refine Equiv.injective (Pseudofunctor.ofPresheaf.objEquiv (P := yoneda.obj T) (op S)) ?_
        have e2 : Pseudofunctor.ofPresheaf.objEquiv (op S)
            ((R.equiv (op S)).obj ⟨⟨y.1⟩⟩).snd = g := (hbse y.1).symm.trans y.2.2
        exact e2.trans rfl
      · -- the inverse map: choose a preimage point of the triple under the equivalence
        have hu : (R.equiv (op S)).obj ((R.equiv (op S)).asEquivalence.inverse.obj c.1) ≅ c.1 :=
          (R.equiv (op S)).asEquivalence.counitIso.app c.1
        have hEq : (R.equiv (op S)).obj (show ULift.{u + 1} (Discrete (R.space.obj (op S))) from
            ⟨⟨Pseudofunctor.ofPresheaf.objEquiv (op S)
              ((R.equiv (op S)).asEquivalence.inverse.obj c.1)⟩⟩) = c.1 := hisoEq _ _ ⟨hu⟩
        refine ⟨Pseudofunctor.ofPresheaf.objEquiv (op S)
          ((R.equiv (op S)).asEquivalence.inverse.obj c.1), ?_, ?_⟩
        · rw [hsrc, hEq]
          exact (congrArg (Pseudofunctor.ofPresheaf.objEquiv (op S)) c.2.1).trans rfl
        · rw [hbse, hEq]
          exact (congrArg (Pseudofunctor.ofPresheaf.objEquiv (op S)) c.2.2).trans rfl
      · -- left_inv: the chosen space-point of the triple over `equiv ⟨⟨y⟩⟩` is `y`
        rintro ⟨y, hy₁, hy₂⟩
        refine Subtype.ext ?_
        have hiso := ((R.equiv (op S)).asEquivalence.unitIso.app
          (show ULift.{u + 1} (Discrete (R.space.obj (op S))) from ⟨⟨y⟩⟩)).symm
        -- hiso : `equiv (inverse (equiv ⟨⟨y⟩⟩)) ≅ ⟨⟨y⟩⟩`
        exact (Pseudofunctor.ofPresheaf.eq_of_hom hiso.hom).trans rfl
      · -- right_inv: the triple chosen from `c` is `c` itself
        rintro ⟨c, hc₁, hc₂⟩
        have hu : (R.equiv (op S)).obj ((R.equiv (op S)).asEquivalence.inverse.obj c) ≅ c :=
          (R.equiv (op S)).asEquivalence.counitIso.app c
        exact Subtype.ext (hisoEq _ _ ⟨hu⟩)
    -- Step C2: fibre triples with both projections `⟨⟨g⟩⟩` are automorphisms of `a_S(g)`
    have hC2 : {c : CategoricalPullback (a.app ⟨op S⟩).toFunctor (a.app ⟨op S⟩).toFunctor //
          c.fst = (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨g⟩⟩) ∧
          c.snd = (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨g⟩⟩)} ≃
        Aut ((a.app ⟨op S⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨g⟩⟩)) := by
      have hTself : ∀ (p q : (a.app ⟨op S⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨g⟩⟩) =
            (a.app ⟨op S⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨g⟩⟩))
          (i : (a.app ⟨op S⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨g⟩⟩) ≅
            (a.app ⟨op S⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨g⟩⟩)),
          (eqToIso p).symm ≪≫ i ≪≫ eqToIso q = i := by
        intro p q i
        cases p; cases q
        simp
      let hC2fun : ∀ c : {c : CategoricalPullback (a.app ⟨op S⟩).toFunctor
          (a.app ⟨op S⟩).toFunctor //
          c.fst = (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨g⟩⟩) ∧
          c.snd = (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨g⟩⟩)},
          Aut ((a.app ⟨op S⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨g⟩⟩)) := fun c =>
        Aut.of (((eqToIso (congrArg (fun o : ULift.{u + 1} (Discrete (S ⟶ T)) =>
          (a.app ⟨op S⟩).toFunctor.obj o) c.2.1)).symm ≪≫ c.1.iso ≪≫
        eqToIso (congrArg (fun o : ULift.{u + 1} (Discrete (S ⟶ T)) =>
          (a.app ⟨op S⟩).toFunctor.obj o) c.2.2)))
      refine ⟨hC2fun, fun α => ⟨CategoricalPullback.mk
          (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨g⟩⟩)
          (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨g⟩⟩) α.asIso, rfl, rfl⟩, ?_, ?_⟩
      · rintro ⟨y, hy₁, hy₂⟩
        rcases y with ⟨f, s, i⟩
        dsimp only at hy₁ hy₂
        have hp := congrArg (fun o : ULift.{u + 1} (Discrete (S ⟶ T)) =>
          (a.app ⟨op S⟩).toFunctor.obj o) hy₁
        have hq := congrArg (fun o : ULift.{u + 1} (Discrete (S ⟶ T)) =>
          (a.app ⟨op S⟩).toFunctor.obj o) hy₂
        subst hy₁; subst hy₂
        refine Subtype.ext (congrArg
          (CategoricalPullback.mk (F := (a.app ⟨op S⟩).toFunctor)
            (G := (a.app ⟨op S⟩).toFunctor)
            (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨g⟩⟩)
            (show ULift.{u + 1} (Discrete (S ⟶ T)) from ⟨⟨g⟩⟩)) ?_)
        simp only [hC2fun]
        exact hTself hp hq i
      · rintro ⟨α⟩
        exact congrArg Aut.of (hTself
          (congrArg (fun o : ULift.{u + 1} (Discrete (S ⟶ T)) =>
            (a.app ⟨op S⟩).toFunctor.obj o) rfl)
          (congrArg (fun o : ULift.{u + 1} (Discrete (S ⟶ T)) =>
            (a.app ⟨op S⟩).toFunctor.obj o) rfl) α)
    exact hC1.trans hC2
  exact ⟨(hStepA.trans (hStepB.trans hStepC)).symm⟩

end HodgeAtoms.Stack.IntegralSubstack
