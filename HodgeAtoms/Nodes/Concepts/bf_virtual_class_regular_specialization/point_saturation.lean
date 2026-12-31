module
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.eqvGen_rel_iff
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u v

/-- Chart images descend to stack points when membership transports
across isomorphic field objects after extending the field. -/
theorem regularSpecialization_pointSaturation (N : StackInGroupoids.{u})
    {M : Type v} (V T : M → Scheme.{u}) (t : ∀ m, T m ⟶ V m)
    (n : ∀ m, StackInGroupoids.Hom (schemeStack (V m)) N)
    (lift : ∀ (L : Type u) [Field L] (m j : M) (a : Spec (.of L) ⟶ T m)
      (b : Spec (.of L) ⟶ V j), Nonempty (((n m).app (.mk (op (Spec (.of L))))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (Spec (.of L) ⟶ V m)) from ⟨⟨a ≫ t m⟩⟩) ≅
      ((n j).app (.mk (op (Spec (.of L))))).toFunctor.obj
        (show ULift.{u + 1} (Discrete (Spec (.of L) ⟶ V j)) from ⟨⟨b⟩⟩)) →
      ∃ (L' : Type u) (_ : Field L') (r : Spec (.of L') ⟶ Spec (.of L))
        (c : Spec (.of L') ⟶ T j), c ≫ t j = r ≫ b) :
    ∃ Z : StackPoints N → Prop, ∀ m (x : V m), x ∈ Set.range (t m) ↔ Z (StackPoints.ofScheme (n m) x) := by
  classical
  have rep (U : Scheme.{u}) (f : StackInGroupoids.Hom (schemeStack U) N) (x : U) :
      StackPoints.ofScheme f x = StackPoints.mk
        ⟨Spec (U.residueField x), ⟨U.residueField x, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (f.app (.mk (op (Spec (U.residueField x))))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (Spec (U.residueField x) ⟶ U)) from
            ⟨⟨U.fromSpecResidueField x⟩⟩)⟩ := by
    refine Quot.sound ⟨Spec (U.residueField x), ⟨U.residueField x, Field.toIsField _,
      ⟨Iso.refl _⟩⟩, 𝟙 _, 𝟙 _, ⟨?_⟩⟩
    apply Functor.mapIso
    refine (Cat.Hom.toNatIso (f.naturality (U.fromSpecResidueField x).op.toLoc)).symm.app
      (show ULift.{u + 1} (Discrete (U ⟶ U)) from ⟨⟨𝟙 U⟩⟩) ≪≫
      (f.app _).toFunctor.mapIso (eqToIso ?_)
    change (show ULift.{u + 1} (Discrete (Spec (U.residueField x) ⟶ U)) from
      ⟨⟨U.fromSpecResidueField x ≫ 𝟙 U⟩⟩) = _
    rw [Category.comp_id]
  refine ⟨fun z => ∃ (m : M) (y : T m), StackPoints.ofScheme (n m) (t m y) = z, fun j x => ⟨?_, ?_⟩⟩
  · rintro ⟨y, rfl⟩
    exact ⟨j, y, rfl⟩
  rintro ⟨m,y,hy⟩
  let F : StackInGroupoids.Hom (schemeStack (T m)) N := (Pseudofunctor.ofPresheafMap (yoneda.map (t m))).vcomp (n m)
  have eq := (rep (T m) F y).symm.trans ((StackPoints.ofScheme_precomp (n m) (t m) y).trans (hy.trans (rep _ (n j) x)))
  rw [StackPoints.mk_eq_mk,
    StackPoints.eqvGen_rel_iff, StackPoints.rel_iff] at eq
  obtain ⟨P, ⟨L,hL,⟨e⟩⟩, i, k, ⟨z⟩⟩ := eq
  let := hL.toField
  let a := i ≫ (T m).fromSpecResidueField y
  let b := k ≫ (V j).fromSpecResidueField x
  have iso : ∀ {U P Q : Scheme.{u}} (f : StackInGroupoids.Hom (schemeStack U) N)
      (p : P ⟶ Q) (q : Q ⟶ U),
      (f.app (.mk (op P))).toFunctor.obj (show ULift.{u + 1} (Discrete (P ⟶ U)) from ⟨⟨p ≫ q⟩⟩) ≅
        (N.toSchPseudofunctor.map p.op.toLoc).toFunctor.obj
          ((f.app (.mk (op Q))).toFunctor.obj (show ULift.{u + 1} (Discrete (Q ⟶ U)) from ⟨⟨q⟩⟩)) :=
    fun f p q => (Cat.Hom.toNatIso (f.naturality p.op.toLoc)).app
      (show ULift.{u + 1} (Discrete (_ ⟶ _)) from ⟨⟨q⟩⟩)
  obtain ⟨L',inst,r,c,hc⟩ := lift L m j (e.inv ≫ a) (e.inv ≫ b) (by
    rw [Category.assoc, show a ≫ t m = i ≫ (T m).fromSpecResidueField y ≫ t m by
      exact Category.assoc _ _ _]
    exact ⟨iso (n m) _ _ ≪≫ (N.toSchPseudofunctor.map e.inv.op.toLoc).toFunctor.mapIso
      (iso (n m) i _ ≪≫ z ≪≫ (iso (n j) k _).symm) ≪≫ (iso (n j) _ _).symm⟩)
  refine ⟨c default, ?_⟩
  change (c ≫ t j) default = x
  rw [hc]
  exact (V j).fromSpecResidueField_apply x _
end HodgeAtoms.Stack
