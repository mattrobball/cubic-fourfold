module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_module_linearization
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.cocycle_trivial.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.cocycle_transport

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1

/-- The two-term cocycle law, as an equation between composites in a category, is unchanged when
all objects and morphisms are replaced by equal ones, one by one. -/
theorem cocycleEquation_congr {C : Type*} [Category C]
    {p₀ p₁ p₂ p₃ p₄ s₀ s₁ s₂ s₃ w₀ w₁ w₂ p₀' p₁' p₂' p₃' p₄' s₀' s₁' s₂' s₃' w₀' w₁' w₂' : C}
    {i₁ : p₀ ⟶ p₁} {m₁ : p₁ ⟶ p₂} {t₁ : p₂ ⟶ p₃} {u₁ : p₃ ⟶ p₄}
    {u₂ : p₀ ⟶ s₀} {i₂ : s₀ ⟶ s₁} {m₂ : s₁ ⟶ s₂} {t₂ : s₂ ⟶ s₃} {u₃ : s₃ ⟶ w₀}
    {i₃ : w₀ ⟶ w₁} {m₃ : w₁ ⟶ w₂} {t₃ : w₂ ⟶ p₄}
    {i₁' : p₀' ⟶ p₁'} {m₁' : p₁' ⟶ p₂'} {t₁' : p₂' ⟶ p₃'} {u₁' : p₃' ⟶ p₄'}
    {u₂' : p₀' ⟶ s₀'} {i₂' : s₀' ⟶ s₁'} {m₂' : s₁' ⟶ s₂'} {t₂' : s₂' ⟶ s₃'} {u₃' : s₃' ⟶ w₀'}
    {i₃' : w₀' ⟶ w₁'} {m₃' : w₁' ⟶ w₂'} {t₃' : w₂' ⟶ p₄'}
    (h : i₁ ≫ m₁ ≫ t₁ ≫ u₁ = (u₂ ≫ i₂ ≫ m₂ ≫ t₂) ≫ u₃ ≫ (i₃ ≫ m₃ ≫ t₃))
    (hp₀ : p₀ = p₀') (hp₁ : p₁ = p₁') (hp₂ : p₂ = p₂') (hp₃ : p₃ = p₃') (hp₄ : p₄ = p₄')
    (hs₀ : s₀ = s₀') (hs₁ : s₁ = s₁') (hs₂ : s₂ = s₂') (hs₃ : s₃ = s₃')
    (hw₀ : w₀ = w₀') (hw₁ : w₁ = w₁') (hw₂ : w₂ = w₂')
    (hi₁ : HEq i₁ i₁') (hm₁ : HEq m₁ m₁') (ht₁ : HEq t₁ t₁')
    (hi₂ : HEq i₂ i₂') (hm₂ : HEq m₂ m₂') (ht₂ : HEq t₂ t₂')
    (hi₃ : HEq i₃ i₃') (hm₃ : HEq m₃ m₃') (ht₃ : HEq t₃ t₃')
    (hu₁ : HEq u₁ u₁') (hu₂ : HEq u₂ u₂') (hu₃ : HEq u₃ u₃') :
    i₁' ≫ m₁' ≫ t₁' ≫ u₁' = (u₂' ≫ i₂' ≫ m₂' ≫ t₂') ≫ u₃' ≫ (i₃' ≫ m₃' ≫ t₃') := by
  subst hp₀ hp₁ hp₂ hp₃ hp₄ hs₀ hs₁ hs₂ hs₃ hw₀ hw₁ hw₂
  cases hi₁
  cases hm₁
  cases ht₁
  cases hi₂
  cases hm₂
  cases ht₂
  cases hi₃
  cases hm₃
  cases ht₃
  cases hu₁
  cases hu₂
  cases hu₃
  exact h

/-- Two transport maps between equal objects agree. -/
theorem eqToHom_heq_of_eq {C : Type*} [Category C] {a b a' b' : C} (ha : a = a') (hb : b = b')
    (h : a = b) (h' : a' = b') : HEq (eqToHom h) (eqToHom h') := by
  subst ha hb
  rfl

/-- Pulling back a module along equal maps to equal stacks gives equal modules. -/
theorem dmModulePullback_obj_congr {R X X' : StackInGroupoids.{u}} (hXX : X' = X)
    {hR : IsDeligneMumford R} {hX' : IsDeligneMumford X'} {hX : IsDeligneMumford X}
    {k' : StackInGroupoids.Hom R X'} {k : StackInGroupoids.Hom R X} (hk : HEq k' k)
    {H' : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor))}
    {H : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (hH : HEq H' H) :
    (dmModulePullback k' hX' hR).obj H' = (dmModulePullback k hX hR).obj H := by
  subst hXX
  cases hk
  cases hH
  rfl

/-- Composites of equal maps of stacks are equal, also when the targets are only equal. -/
theorem vcomp_heq_of_heq {R P X X' : StackInGroupoids.{u}} (hXX : X' = X)
    {m' m : StackInGroupoids.Hom R P} (hm : m' = m)
    {q' : StackInGroupoids.Hom P X'} {q : StackInGroupoids.Hom P X} (hq : HEq q' q) :
    @HEq (StackInGroupoids.Hom R X') (Pseudofunctor.StrongTrans.vcomp m' q')
      (StackInGroupoids.Hom R X) (Pseudofunctor.StrongTrans.vcomp m q) := by
  subst hXX hm
  cases hq
  rfl

/-- Pulling back equal morphisms between equal modules along equal maps gives equal morphisms. -/
theorem dmModulePullback_map_heq {R P : StackInGroupoids.{u}}
    {hR : IsDeligneMumford R} {hP : IsDeligneMumford P}
    {m' m : StackInGroupoids.Hom R P} (hm : m' = m)
    {A' B' A B : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing P.toSchPseudofunctor))}
    (hA : A' = A) (hB : B' = B) {f' : A' ⟶ B'} {f : A ⟶ B} (hf : HEq f' f) :
    HEq ((dmModulePullback m' hP hR).map f') ((dmModulePullback m hP hR).map f) := by
  subst hm hA hB
  cases hf
  rfl

/-- The composition comparison of module pullbacks depends only on the maps, the target stack and
the module up to equality. -/
theorem dmModulePullbackComp_hom_app_heq {R P X X' : StackInGroupoids.{u}} (hXX : X' = X)
    {hR : IsDeligneMumford R} {hP : IsDeligneMumford P} {hX' : IsDeligneMumford X'}
    {hX : IsDeligneMumford X} {m' m : StackInGroupoids.Hom R P} (hm : m' = m)
    {q' : StackInGroupoids.Hom P X'} {q : StackInGroupoids.Hom P X} (hq : HEq q' q)
    {H' : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor))}
    {H : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (hH : HEq H' H) :
    HEq ((dmModulePullbackComp m' q' hR hP hX').hom.app H')
      ((dmModulePullbackComp m q hR hP hX).hom.app H) := by
  subst hXX hm
  cases hq
  cases hH
  rfl

/-- The same for the inverse of the composition comparison. -/
theorem dmModulePullbackComp_inv_app_heq {R P X X' : StackInGroupoids.{u}} (hXX : X' = X)
    {hR : IsDeligneMumford R} {hP : IsDeligneMumford P} {hX' : IsDeligneMumford X'}
    {hX : IsDeligneMumford X} {m' m : StackInGroupoids.Hom R P} (hm : m' = m)
    {q' : StackInGroupoids.Hom P X'} {q : StackInGroupoids.Hom P X} (hq : HEq q' q)
    {H' : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor))}
    {H : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (hH : HEq H' H) :
    HEq ((dmModulePullbackComp m' q' hR hP hX').inv.app H')
      ((dmModulePullbackComp m q hR hP hX).inv.app H) := by
  subst hXX hm
  cases hq
  cases hH
  rfl

/-- For a group action whose action morphism `a` equals the projection `q`, the cocycle law of a
linearization says that the resulting automorphism of `q^* H` is multiplicative after pullback to
the triple product. All maps of stacks are variables, tied to the structure maps of the action by
equations. -/
theorem linearization_cocycle_transport
    (S : Scheme.{u}) (G : Over S) [GrpObj G]
    {X : StackInGroupoids.{u}} {toBase : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X)
    (action : DmStackGroupAction (S := S) (G := G) X toBase)
    (hP : IsDeligneMumford (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (hR : IsDeligneMumford (tripDom (G := G) toBase))
    (H : SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (lin : DmStackModuleLinearization S G hX action hP hR H)
    (a q : StackInGroupoids.Hom (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X X)
    (m b rr : StackInGroupoids.Hom (tripDom (G := G) toBase)
      (Stack.groupSchemeActionProduct G ⟨X, toBase⟩).X)
    (ha : HEq action.smul a)
    (hq : HEq (groupSchemeActionProjectionPseudofunctor (S := S) (G := G) ⟨X, toBase⟩) q)
    (hm : action.mulWhisker = m)
    (hb : Pseudofunctor.StrongTrans.vcomp action.assoc action.actWhisker = b)
    (hr : action.faceDrop = rr)
    (haq : a = q)
    (hmq : Pseudofunctor.StrongTrans.vcomp m q = Pseudofunctor.StrongTrans.vcomp rr q)
    (hbq : Pseudofunctor.StrongTrans.vcomp b q = Pseudofunctor.StrongTrans.vcomp rr q)
    (l : (dmModulePullback q hX hP).obj H ≅ (dmModulePullback a hX hP).obj H)
    (hl : HEq lin.lin.inv l.inv) :
    (dmModulePullbackComp rr q hR hP hX ≪≫
        dmModulePullbackCongr hX hR hmq.symm ≪≫
        (dmModulePullbackComp m q hR hP hX).symm).hom.app H ≫
      (dmModulePullback m hP hR).map
        (l.hom ≫ (dmModulePullbackCongr hX hP haq).hom.app H) ≫
      (dmModulePullbackComp rr q hR hP hX ≪≫
        dmModulePullbackCongr hX hR hmq.symm ≪≫
        (dmModulePullbackComp m q hR hP hX).symm).inv.app H =
    (dmModulePullback rr hP hR).map
        (l.hom ≫ (dmModulePullbackCongr hX hP haq).hom.app H) ≫
      ((dmModulePullbackComp rr q hR hP hX ≪≫
          dmModulePullbackCongr hX hR hbq.symm ≪≫
          (dmModulePullbackComp b q hR hP hX).symm).hom.app H ≫
        (dmModulePullback b hP hR).map
          (l.hom ≫ (dmModulePullbackCongr hX hP haq).hom.app H) ≫
        (dmModulePullbackComp rr q hR hP hX ≪≫
          dmModulePullbackCongr hX hR hbq.symm ≪≫
          (dmModulePullbackComp b q hR hP hX).symm).inv.app H) := by
  have hmul : Pseudofunctor.StrongTrans.vcomp m a = Pseudofunctor.StrongTrans.vcomp b a := by
    cases ha
    cases hm
    cases hb
    exact action.mul_smul
  have hba : Pseudofunctor.StrongTrans.vcomp b q = Pseudofunctor.StrongTrans.vcomp rr a :=
    hbq.trans (congrArg (Pseudofunctor.StrongTrans.vcomp rr) haq.symm)
  have hexp := twoTermCocycleLaw_expanded S G hX action hP hR lin.lin lin.cocycle
  have hHH : HEq H H := HEq.refl H
  refine dmModulePullback_cocycle_transport hX hP hR a q m b rr haq hmq hmul hba hbq H l ?_
  refine cocycleEquation_congr hexp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_
  · exact dmModulePullback_obj_congr rfl (vcomp_heq_of_heq rfl hm ha) hHH
  · exact dmModulePullback_obj_congr rfl (heq_of_eq hm)
      (heq_of_eq (dmModulePullback_obj_congr rfl ha hHH))
  · exact dmModulePullback_obj_congr rfl (heq_of_eq hm)
      (heq_of_eq (dmModulePullback_obj_congr rfl hq hHH))
  · exact dmModulePullback_obj_congr rfl (vcomp_heq_of_heq rfl hm hq) hHH
  · exact dmModulePullback_obj_congr rfl (vcomp_heq_of_heq rfl hr hq) hHH
  · exact dmModulePullback_obj_congr rfl (vcomp_heq_of_heq rfl hb ha) hHH
  · exact dmModulePullback_obj_congr rfl (heq_of_eq hb)
      (heq_of_eq (dmModulePullback_obj_congr rfl ha hHH))
  · exact dmModulePullback_obj_congr rfl (heq_of_eq hb)
      (heq_of_eq (dmModulePullback_obj_congr rfl hq hHH))
  · exact dmModulePullback_obj_congr rfl (vcomp_heq_of_heq rfl hb hq) hHH
  · exact dmModulePullback_obj_congr rfl (vcomp_heq_of_heq rfl hr ha) hHH
  · exact dmModulePullback_obj_congr rfl (heq_of_eq hr)
      (heq_of_eq (dmModulePullback_obj_congr rfl ha hHH))
  · exact dmModulePullback_obj_congr rfl (heq_of_eq hr)
      (heq_of_eq (dmModulePullback_obj_congr rfl hq hHH))
  · exact dmModulePullbackComp_inv_app_heq rfl hm ha hHH
  · exact dmModulePullback_map_heq hm (dmModulePullback_obj_congr rfl ha hHH)
      (dmModulePullback_obj_congr rfl hq hHH) hl
  · exact dmModulePullbackComp_hom_app_heq rfl hm hq hHH
  · exact dmModulePullbackComp_inv_app_heq rfl hb ha hHH
  · exact dmModulePullback_map_heq hb (dmModulePullback_obj_congr rfl ha hHH)
      (dmModulePullback_obj_congr rfl hq hHH) hl
  · exact dmModulePullbackComp_hom_app_heq rfl hb hq hHH
  · exact dmModulePullbackComp_inv_app_heq rfl hr ha hHH
  · exact dmModulePullback_map_heq hr (dmModulePullback_obj_congr rfl ha hHH)
      (dmModulePullback_obj_congr rfl hq hHH) hl
  · exact dmModulePullbackComp_hom_app_heq rfl hr hq hHH
  · exact eqToHom_heq_of_eq (dmModulePullback_obj_congr rfl (vcomp_heq_of_heq rfl hm hq) hHH)
      (dmModulePullback_obj_congr rfl (vcomp_heq_of_heq rfl hr hq) hHH) _ _
  · exact eqToHom_heq_of_eq (dmModulePullback_obj_congr rfl (vcomp_heq_of_heq rfl hm ha) hHH)
      (dmModulePullback_obj_congr rfl (vcomp_heq_of_heq rfl hb ha) hHH) _ _
  · exact eqToHom_heq_of_eq (dmModulePullback_obj_congr rfl (vcomp_heq_of_heq rfl hb hq) hHH)
      (dmModulePullback_obj_congr rfl (vcomp_heq_of_heq rfl hr ha) hHH) _ _

end HodgeAtoms
