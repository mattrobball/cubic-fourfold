module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.AlgebraicGeometry.Properties
import HodgeAtoms.Nodes.def.chow.stack_coarse_generic_point_eq_of_iso
import HodgeAtoms.Nodes.def.chow.stack_point_of_scheme.api.ofScheme_precomp
import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.instSubsingletonHom_CategoryObjLocallyDiscreteOppositeCatPre

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A fibrewise equivalence `k : h_U ⟶ V` from the stack of a scheme is surjective on points:
every point of `V` is the class of a point of `U`. -/
@[blueprint "birational_alg_space.scheme_open_from_projection.points_surjective"]
theorem stackPoints_ofScheme_surjective_of_isFiberwiseEquiv {U : Scheme.{u}}
    {V : StackInGroupoids.{u}} (k : StackInGroupoids.Hom (schemeStack U) V)
    (hk : k.IsFiberwiseEquiv) :
    Function.Surjective (StackPoints.ofScheme k) := by
  classical
  intro y
  rcases Quot.exists_rep y with ⟨a, hya⟩
  rcases a with ⟨S, hS, x⟩
  have hField : Subsingleton S ∧ Nonempty S := by
    obtain ⟨K, hK, ⟨e⟩⟩ := hS
    let _ := hK.toField
    let e : S ≅ Spec (CommRingCat.of K) := e
    refine ⟨⟨fun s₁ s₂ => ?_⟩, ⟨e.inv default⟩⟩
    rw [← Scheme.hom_inv_apply e s₁, ← Scheme.hom_inv_apply e s₂,
      Subsingleton.elim (e.hom s₁) (e.hom s₂)]
  let s : S := Classical.choice hField.2
  let F := (k.app (.mk (op S))).toFunctor
  have hF : F.EssSurj := by
    have hEq : F.IsEquivalence :=
      (StackInGroupoids.Hom.isFiberwiseEquiv_iff k).1 hk S
    letI : F.IsEquivalence := hEq
    infer_instance
  obtain ⟨z, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := F) x
  change ULift (Discrete (S ⟶ U)) at z
  rcases z with ⟨⟨f⟩⟩
  let q : StackInGroupoids.Hom (schemeStack S) V :=
    (HodgeAtoms.Stack.ofPresheafHom (yoneda.map f)).vcomp k
  have hq : StackPoints.ofScheme q s = StackPoints.ofObj (F.obj ⟨⟨f⟩⟩) s := by
    rfl
  have hpre : StackPoints.ofScheme q s = StackPoints.ofScheme k (f s) := by
    exact StackPoints.ofScheme_precomp k f s
  have htarget : StackPoints.ofObj x s = y := by
    rw [← hya]
    apply Quot.sound
    refine ⟨Spec (S.residueField s), ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
      𝟙 _, S.fromSpecResidueField s, ?_⟩
    exact ⟨(Cat.Hom.toNatIso (V.toSchPseudofunctor.mapId
      (.mk (op (Spec (S.residueField s)))))).app
        ((V.toSchPseudofunctor.map (S.fromSpecResidueField s).op.toLoc).toFunctor.obj x)⟩
  refine ⟨f s, ?_⟩
  calc
    StackPoints.ofScheme k (f s) = StackPoints.ofScheme q s := hpre.symm
    _ = StackPoints.ofObj (F.obj ⟨⟨f⟩⟩) s := hq
    _ = StackPoints.ofObj x s := coarseGenericPoint_eq_of_iso _ _ e s
    _ = y := htarget

end HodgeAtoms.Stack
