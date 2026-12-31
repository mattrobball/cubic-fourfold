module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.AlgebraicGeometry.Stalk

public section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace

namespace HodgeAtoms.Stack

universe u

/-- Minted sub-step of `genericFiberPullbackFiniteChart_exists` (the
transport formerly packaged in the retired `genericRankPosOpenRestriction`):
positivity of the
generic finrank is unchanged when the source morphism is precomposed with
an isomorphism of schemes. The pullbacks of `t` and of `e.hom ≫ t` along
`B.fromSpecStalk (genericPoint B)` are isomorphic schemes over
`Spec B.functionField` (the canonical isomorphism of pullbacks along an
isomorphism in the first factor), so their rings of global sections are
isomorphic as `B.functionField`-algebras and have the same finrank. -/
@[blueprint "generic_rank_pos_iso_precomp"]
theorem genericRankPosIsoPrecomp {B U U' : Scheme.{u}}
    [IsIntegral B] (t : U ⟶ B) (e : U' ≅ U)
    (hpos : 0 < @Module.finrank B.functionField
          ↥((Limits.pullback t (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) _ _
          (@Algebra.toModule _ _ _ _
            (((Scheme.ΓSpecIso B.functionField).inv ≫
              (Limits.pullback.snd t (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra))) :
    0 < (letI : Algebra B.functionField
            ((Limits.pullback (e.hom ≫ t) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
            ((Scheme.ΓSpecIso B.functionField).inv ≫
              (Limits.pullback.snd (e.hom ≫ t) (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra;
          Module.finrank B.functionField
            ((Limits.pullback (e.hom ≫ t) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤))) := by
  classical
  -- Canonical isomorphism of pullbacks along the isomorphism `e`.
  let Φ : Limits.pullback (e.hom ≫ t) (B.fromSpecStalk (genericPoint B)) ≅
      Limits.pullback t (B.fromSpecStalk (genericPoint B)) :=
    { hom := Limits.pullback.lift
        (Limits.pullback.fst (e.hom ≫ t) (B.fromSpecStalk (genericPoint B)) ≫ e.hom)
        (Limits.pullback.snd (e.hom ≫ t) (B.fromSpecStalk (genericPoint B)))
        (by
          rw [Category.assoc]
          exact Limits.pullback.condition)
      inv := Limits.pullback.lift
        (Limits.pullback.fst t (B.fromSpecStalk (genericPoint B)) ≫ e.inv)
        (Limits.pullback.snd t (B.fromSpecStalk (genericPoint B)))
        (by
          rw [Category.assoc, ← Category.assoc e.inv e.hom t, Iso.inv_hom_id,
            Category.id_comp]
          exact Limits.pullback.condition)
      hom_inv_id := by
        apply Limits.pullback.hom_ext <;> simp [Category.assoc]
      inv_hom_id := by
        apply Limits.pullback.hom_ext <;> simp [Category.assoc] }
  have hsnd : Φ.inv ≫
        Limits.pullback.snd (e.hom ≫ t) (B.fromSpecStalk (genericPoint B)) =
      Limits.pullback.snd t (B.fromSpecStalk (genericPoint B)) :=
    Limits.pullback.lift_snd _ _ _
  -- The two `B.functionField`-algebra structures on the rings of sections.
  letI algA : Algebra B.functionField
      ((Limits.pullback t (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
    ((Scheme.ΓSpecIso B.functionField).inv ≫
      (Limits.pullback.snd t (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra
  letI algB : Algebra B.functionField
      ((Limits.pullback (e.hom ≫ t) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
    ((Scheme.ΓSpecIso B.functionField).inv ≫
      (Limits.pullback.snd (e.hom ≫ t) (B.fromSpecStalk (genericPoint B))).appTop).hom.toAlgebra
  -- The ring isomorphism of global sections induced by `Φ`.
  let eΓ : ↥((Limits.pullback (e.hom ≫ t) (B.fromSpecStalk (genericPoint B))).presheaf.obj
        (op ⊤)) ≃+*
      ↥((Limits.pullback t (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
    { toFun := Φ.inv.appTop.hom
      invFun := Φ.hom.appTop.hom
      left_inv := fun x => by
        have h := congrFun (congrArg (fun g => g.appTop.hom) Φ.hom_inv_id) x
        simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply,
          Scheme.Hom.id_appTop, CommRingCat.id_apply] at h
        exact h
      right_inv := fun x => by
        have h := congrFun (congrArg (fun g => g.appTop.hom) Φ.inv_hom_id) x
        simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply,
          Scheme.Hom.id_appTop, CommRingCat.id_apply] at h
        exact h
      map_mul' := fun x y => map_mul _ x y
      map_add' := fun x y => map_add _ x y }
  have hcompat : ∀ x : B.functionField,
      eΓ (algebraMap B.functionField
        ↥((Limits.pullback (e.hom ≫ t) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) x) =
      algebraMap B.functionField
        ↥((Limits.pullback t (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) x := by
    intro x
    have happ := congrFun (congrArg (fun g => g.appTop.hom) hsnd)
      ((Scheme.ΓSpecIso B.functionField).inv.hom x)
    simp only [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply] at happ
    show Φ.inv.appTop.hom (algebraMap B.functionField
        ↥((Limits.pullback (e.hom ≫ t) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) x) =
      algebraMap B.functionField
        ↥((Limits.pullback t (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) x
    simpa [RingHom.algebraMap_toAlgebra] using happ
  have hfin : Module.finrank B.functionField
        ↥((Limits.pullback (e.hom ≫ t) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) =
      Module.finrank B.functionField
        ↥((Limits.pullback t (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤)) :=
    (AlgEquiv.ofCommutes eΓ hcompat).toLinearEquiv.finrank_eq
  show 0 < Module.finrank B.functionField
    ↥((Limits.pullback (e.hom ≫ t) (B.fromSpecStalk (genericPoint B))).presheaf.obj (op ⊤))
  rw [hfin]
  exact hpos

end HodgeAtoms.Stack
