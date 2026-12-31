module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_immersion_points_closed.fiber_lift
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Filtered
import Mathlib.CategoryTheory.Monoidal.Braided.Opposite
import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A closed immersion `i : X ⟶ Y` of stacks in groupoids induces a closed map `|X| → |Y|` of
point spaces: every map of point spaces sending the point of a scheme point `s` of `T` given by
`t : h_T ⟶ X` to the point of `s` given by `h_T ⟶ X ⟶ Y` is closed. -/
@[blueprint "reduced_image.closed_immersion_points_closed"]
theorem IsClosedImmersion.isClosedMap_points {X Y : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom X Y) (hi : IsClosedImmersion i)
    (f : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y)
    (hf : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      f (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t i) s) :
    @IsClosedMap _ _ (dmFiniteTypeProperStacks.pointsTopology X)
      (dmFiniteTypeProperStacks.pointsTopology Y) f := by
  classical
  intro C hC
  have hYoneda : ∀ (A : StackInGroupoids.{u}) (S : Scheme.{u})
      (x : A.toSchPseudofunctor.obj ⟨op S⟩),
      ∃ t : StackInGroupoids.Hom (schemeStack S) A,
        ∀ (T : Scheme.{u}) (g : T ⟶ S),
          ((t.app ⟨op T⟩).toFunctor.obj
              (show ULift.{u + 1} (Discrete (T ⟶ S)) from ⟨⟨g⟩⟩)) =
            (A.toSchPseudofunctor.map g.op.toLoc).toFunctor.obj x := by
    intro A S x
    let F := A.toSchPseudofunctor
    let tApp (b : LocallyDiscrete Scheme.{u}ᵒᵖ) :
        ((schemeStack S).toSchPseudofunctor.obj b) ⥤ F.obj b :=
      { obj := fun u => (F.map (pt (yoneda.obj S) u).op.toLoc).toFunctor.obj x
        map := fun {u v} φ => eqToHom (by rw [hom_eq (yoneda.obj S) φ])
        map_id := fun _ => by simp
        map_comp := fun _ _ => by simp }
    let t : (schemeStack S).toSchPseudofunctor.StrongTrans F :=
      { app := fun b => (tApp b).toCatHom
        naturality := fun {a b} k =>
          Cat.Hom.isoMk (NatIso.ofComponents
            (fun u => (Cat.Hom.toNatIso (F.mapComp (pt (yoneda.obj S) u).op.toLoc k)).app x)
            (fun {u v} φ => by
              have hEq : pt (yoneda.obj S) u = pt (yoneda.obj S) v := hom_eq (yoneda.obj S) φ
              have huv : u = v := pt_injective hEq
              subst huv
              have hφ : φ = 𝟙 u := by
                rcases φ with ⟨⟨_⟩⟩
                rfl
              rw [hφ]
              erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
                Category.id_comp, Category.comp_id]))
        naturality_naturality := fun {a b f₁ f₂} α => by
          obtain rfl : f₁ = f₂ := LocallyDiscrete.eq_of_hom α
          obtain rfl : α = 𝟙 _ := Subsingleton.elim _ _
          apply Cat.Hom₂.ext
          ext u
          simp [tApp]
        naturality_id := fun a => by
          apply Cat.Hom₂.ext
          ext u
          have h := congrArg (fun m => m.toNatTrans.app x)
            (F.map₂_right_unitor (pt (yoneda.obj S) u).op.toLoc)
          simp [tApp, Bicategory.Strict.rightUnitor_eqToIso, PrelaxFunctor.map₂_eqToHom] at h ⊢
          exact h.symm
        naturality_comp := fun {a b d} f₁ f₂ => by
          apply Cat.Hom₂.ext
          ext u
          have h := congrArg (fun m => m.toNatTrans.app x)
            (F.map₂_associator (pt (yoneda.obj S) u).op.toLoc f₁ f₂)
          simp [tApp, Bicategory.Strict.associator_eqToIso, PrelaxFunctor.map₂_eqToHom] at h ⊢
          have hmul :
              (eqToHom (by rw [Category.assoc]) :
                (F.map (((pt (yoneda.obj S) u).op.toLoc ≫ f₁) ≫ f₂)).toFunctor.obj x ⟶
                  (F.map ((pt (yoneda.obj S) u).op.toLoc ≫ f₁ ≫ f₂)).toFunctor.obj x) ≫
                ((F.mapComp (pt (yoneda.obj S) u).op.toLoc (f₁ ≫ f₂)).hom.toNatTrans.app x ≫
                  (F.mapComp f₁ f₂).hom.toNatTrans.app
                    ((F.map (pt (yoneda.obj S) u).op.toLoc).toFunctor.obj x)) =
              (F.mapComp ((pt (yoneda.obj S) u).op.toLoc ≫ f₁) f₂).hom.toNatTrans.app x ≫
                (F.map f₂).toFunctor.map
                  ((F.mapComp (pt (yoneda.obj S) u).op.toLoc f₁).hom.toNatTrans.app x) := by
            rw [h]
            simp only [Category.assoc]
            have hinv1 : (F.mapComp (pt (yoneda.obj S) u).op.toLoc (f₁ ≫ f₂)).inv.toNatTrans.app x ≫
                (F.mapComp (pt (yoneda.obj S) u).op.toLoc (f₁ ≫ f₂)).hom.toNatTrans.app x = 𝟙 _ :=
              Cat.Hom.inv_hom_id_toNatTrans_app _ _
            have hinv2 : (F.mapComp f₁ f₂).inv.toNatTrans.app
                  ((F.map (pt (yoneda.obj S) u).op.toLoc).toFunctor.obj x) ≫
                (F.mapComp f₁ f₂).hom.toNatTrans.app
                  ((F.map (pt (yoneda.obj S) u).op.toLoc).toFunctor.obj x) = 𝟙 _ :=
              Cat.Hom.inv_hom_id_toNatTrans_app _ _
            rw [← Category.assoc ((F.mapComp (pt (yoneda.obj S) u).op.toLoc (f₁ ≫ f₂)).inv.toNatTrans.app x),
              hinv1, Category.id_comp, hinv2]
            erw [Category.comp_id]
          change (F.mapComp (pt (yoneda.obj S) u).op.toLoc (f₁ ≫ f₂)).hom.toNatTrans.app x ≫
              (F.mapComp f₁ f₂).hom.toNatTrans.app
                ((F.map (pt (yoneda.obj S) u).op.toLoc).toFunctor.obj x) =
            (eqToHom (by rw [Category.assoc]) :
              (F.map ((pt (yoneda.obj S) u).op.toLoc ≫ f₁ ≫ f₂)).toFunctor.obj x ⟶
                (F.map (((pt (yoneda.obj S) u).op.toLoc ≫ f₁) ≫ f₂)).toFunctor.obj x) ≫
              ((F.mapComp ((pt (yoneda.obj S) u).op.toLoc ≫ f₁) f₂).hom.toNatTrans.app x ≫
                (F.map f₂).toFunctor.map
                  ((F.mapComp (pt (yoneda.obj S) u).op.toLoc f₁).hom.toNatTrans.app x))
          rw [← hmul, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] }
    exact ⟨t, fun _ _ => rfl⟩
  have hSpecNonempty : ∀ {S : Scheme.{u}}, IsSpecOfField S → Nonempty S := by
    rintro S ⟨K, hK, ⟨e⟩⟩
    let _ : Field K := hK.toField
    exact ⟨e.inv ⟨⊥, Ideal.isPrime_bot⟩⟩
  have hfieldPresentation : ∀ (A : StackInGroupoids.{u}) (S : Scheme.{u})
      (hS : IsSpecOfField S) (x : A.toSchPseudofunctor.obj ⟨op S⟩),
      ∃ s : S, ∃ t : StackInGroupoids.Hom (schemeStack S) A,
        dmFiniteTypeProperStacks.pointOfScheme A S t s =
          (Quot.mk _ ⟨S, hS, x⟩ : StackPoints A) := by
    intro A S hS x
    obtain ⟨t, ht⟩ := hYoneda A S x
    let s : S := Classical.choice (hSpecNonempty hS)
    refine ⟨s, t, ?_⟩
    change StackPoints.ofScheme t s = _
    let L : Scheme.{u} := Spec (S.residueField s)
    let c : L ⟶ S := S.fromSpecResidueField s
    have hL : IsSpecOfField L :=
      ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩
    have hEq : (t.app ⟨op S⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩) =
        (A.toSchPseudofunctor.map (𝟙 S).op.toLoc).toFunctor.obj x := ht S (𝟙 S)
    let y : A.toSchPseudofunctor.obj ⟨op L⟩ :=
      (A.toSchPseudofunctor.map c.op.toLoc).toFunctor.obj
        ((t.app ⟨op S⟩).toFunctor.obj
          (show ULift.{u + 1} (Discrete (S ⟶ S)) from ⟨⟨𝟙 S⟩⟩))
    have hy : y ≅ (A.toSchPseudofunctor.map c.op.toLoc).toFunctor.obj x :=
      eqToIso (congrArg (fun z =>
        (A.toSchPseudofunctor.map c.op.toLoc).toFunctor.obj z) hEq) ≪≫
        (A.toSchPseudofunctor.map c.op.toLoc).toFunctor.mapIso
          ((Cat.Hom.toNatIso (A.toSchPseudofunctor.mapId ⟨op S⟩)).app x)
    have hId : (A.toSchPseudofunctor.map (𝟙 L).op.toLoc).toFunctor.obj y ≅ y :=
      (Cat.Hom.toNatIso (A.toSchPseudofunctor.mapId ⟨op L⟩)).app y
    apply Quot.sound
    exact ⟨L, hL, 𝟙 L, c, ⟨hId ≪≫ hy⟩⟩
  have htest : ∀ (U : Scheme.{u}) (q : StackInGroupoids.Hom (schemeStack U) Y),
      @IsClosed U inferInstance
        ((dmFiniteTypeProperStacks.pointOfScheme Y U q) ⁻¹' (f '' C)) := by
    intro U q
    let W := twoFibreProductStack i q
    let π₁ : StackInGroupoids.Hom W X := TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} i q
    let g : StackPoints W → StackPoints X :=
      Classical.choose (points_map_continuous (X := W) (Y := X) π₁)
    have hg : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology W)
        (dmFiniteTypeProperStacks.pointsTopology X) g :=
      (Classical.choose_spec (points_map_continuous (X := W) (Y := X) π₁)).1
    let _ : TopologicalSpace (StackPoints W) := StackPoints.instTopologicalSpace W
    let _ : TopologicalSpace (StackPoints X) := StackPoints.instTopologicalSpace X
    obtain ⟨Z, j, ψ, hj, hfactor, _hsecondProjection, hlift⟩ :=
      IsClosedImmersion.fiberPointFactorization i hi U q f hf
    let D : Set Z := (g ∘ ψ) ⁻¹' C
    have hg' : Continuous g := by
      change @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology W)
        (dmFiniteTypeProperStacks.pointsTopology X) g
      exact hg
    have hC' : @IsClosed (StackPoints X) (StackPoints.instTopologicalSpace X) C := by
      exact hC
    have hD : IsClosed D := by
      change @IsClosed Z inferInstance ((g ∘ ψ) ⁻¹' C)
      exact hC'.preimage (hg'.comp ψ.continuous_toFun)
    have hset : (dmFiniteTypeProperStacks.pointOfScheme Y U q) ⁻¹' (f '' C) = j '' D := by
      ext u
      constructor
      · rintro ⟨x, hx, hxu⟩
        obtain ⟨z, hzg, hzu⟩ := hlift x u hxu
        refine ⟨z, ?_, hzu⟩
        change g (ψ z) ∈ C
        change g (ψ z) = x at hzg
        rw [hzg]
        exact hx
      · rintro ⟨z, hz, hzu⟩
        refine ⟨g (ψ z), ?_, ?_⟩
        · change g (ψ z) ∈ C at hz
          exact hz
        ·
          calc
            f (g (ψ z)) = dmFiniteTypeProperStacks.pointOfScheme Y U q (j z) := hfactor z
            _ = dmFiniteTypeProperStacks.pointOfScheme Y U q u :=
              congrArg (dmFiniteTypeProperStacks.pointOfScheme Y U q) hzu
    rw [hset]
    exact hj.isClosedEmbedding.isClosedMap D hD
  have h_image : @IsClosed _ (dmFiniteTypeProperStacks.pointsTopology Y) (f '' C) := by
    change @IsClosed _ (StackPoints.instTopologicalSpace Y) (f '' C)
    rw [← isOpen_compl_iff]
    rw [isOpen_iSup_iff]
    intro U
    rw [isOpen_iSup_iff]
    intro q
    rw [isOpen_coinduced, Set.preimage_compl, isOpen_compl_iff]
    exact htest U q
  exact h_image

end HodgeAtoms.Stack
