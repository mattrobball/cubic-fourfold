module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_realization_properties
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.dm_derived_action_descent_public.PresentationSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition_public.CochainPresentationCompatSquare
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.TorusStableMapPostcompositionAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.perfect_amplitude_complex
public import HodgeAtoms.Nodes.«def».chow.edidin_graham_mixed_quotient

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors_public.moduleWeightProjector
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.pull
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.unit.api
import HodgeAtoms.Nodes.Concepts.equivariant_marked_cotangent_line.restrict_linearization.cocycle.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.equivariantLinearization_hbq

public noncomputable section

open Opposite CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory

private theorem dmModulePullbackHom_comp_left_id {T D X : StackInGroupoids.{0}}
    (k : StackInGroupoids.Hom T D) (hT : IsDeligneMumford T)
    (hD : IsDeligneMumford D) (hX : IsDeligneMumford X)
    {p q : StackInGroupoids.Hom D X}
    {M : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (u : (dmModulePullback p hX hD).obj M ≅ (dmModulePullback p hX hD).obj M)
    (f : (dmModulePullback p hX hD).obj M ⟶ (dmModulePullback q hX hD).obj M)
    (hu : (dmModulePullback k hD hT).map u.hom =
      𝟙 ((dmModulePullback k hD hT).obj ((dmModulePullback p hX hD).obj M))) :
    dmModulePullbackHom k hT hD hX (u.inv ≫ f) = dmModulePullbackHom k hT hD hX f := by
  have aux :
      ∀ {𝒜 ℬ 𝒞 : Type 2} [Category.{1} 𝒜] [Category.{1} ℬ] [Category.{1} 𝒞]
        (F G : 𝒜 ⥤ ℬ) (K : ℬ ⥤ 𝒞) {F' G' : 𝒜 ⥤ 𝒞}
        (α : F ⋙ K ≅ F') (β : G ⋙ K ≅ G')
        {N : 𝒜} (e : F.obj N ≅ F.obj N) (g : F.obj N ⟶ G.obj N),
        K.map e.hom = 𝟙 (K.obj (F.obj N)) →
        α.inv.app N ≫ K.map (e.inv ≫ g) ≫ β.hom.app N =
          α.inv.app N ≫ K.map g ≫ β.hom.app N := by
    intro 𝒜 ℬ 𝒞 _ _ _ F G K F' G' α β N e g he
    have hinv : K.map e.inv = 𝟙 (K.obj (F.obj N)) := by
      have h1 : K.map e.inv ≫ K.map e.hom = 𝟙 (K.obj (F.obj N)) := by
        rw [← CategoryTheory.Functor.map_comp, e.inv_hom_id, CategoryTheory.Functor.map_id]
      rw [he, Category.comp_id] at h1
      exact h1
    rw [CategoryTheory.Functor.map_comp, hinv, Category.id_comp]
  rw [dmModulePullbackHom_def, dmModulePullbackHom_def]
  exact aux (dmModulePullback p hX hD) (dmModulePullback q hX hD)
    (dmModulePullback k hD hT) (dmModulePullbackComp k p hT hD hX)
    (dmModulePullbackComp k q hT hD hX) u f hu

private theorem dmModulePullbackHom_comp_right_endo {T D X : StackInGroupoids.{0}}
    (k : StackInGroupoids.Hom T D) (hT : IsDeligneMumford T)
    (hD : IsDeligneMumford D) (hX : IsDeligneMumford X)
    {p q : StackInGroupoids.Hom D X}
    {M : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (f : (dmModulePullback p hX hD).obj M ⟶ (dmModulePullback q hX hD).obj M)
    (g : (dmModulePullback q hX hD).obj M ⟶ (dmModulePullback q hX hD).obj M)
    (w : ∀ N : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing T.toSchPseudofunctor)), N ⟶ N)
    (hw_nat : ∀ {U V : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing T.toSchPseudofunctor))}
      (φ : U ⟶ V), w U ≫ φ = φ ≫ w V)
    (hg : (dmModulePullback k hD hT).map g =
      w ((dmModulePullback k hD hT).obj ((dmModulePullback q hX hD).obj M))) :
    dmModulePullbackHom k hT hD hX (f ≫ g) =
      dmModulePullbackHom k hT hD hX f ≫
        w ((dmModulePullback (Pseudofunctor.StrongTrans.vcomp k q) hX hT).obj M) := by
  have aux :
      ∀ {𝒜 ℬ 𝒞 : Type 2} [Category.{1} 𝒜] [Category.{1} ℬ] [Category.{1} 𝒞]
        (F G : 𝒜 ⥤ ℬ) (K : ℬ ⥤ 𝒞) {F' G' : 𝒜 ⥤ 𝒞}
        (α : F ⋙ K ≅ F') (β : G ⋙ K ≅ G')
        {N : 𝒜} (f' : F.obj N ⟶ G.obj N) (g' : G.obj N ⟶ G.obj N)
        (w' : ∀ X : 𝒞, X ⟶ X)
        (hw' : ∀ {U V : 𝒞} (φ : U ⟶ V), w' U ≫ φ = φ ≫ w' V),
        K.map g' = w' (K.obj (G.obj N)) →
        α.inv.app N ≫ K.map (f' ≫ g') ≫ β.hom.app N =
          (α.inv.app N ≫ K.map f' ≫ β.hom.app N) ≫ w' (G'.obj N) := by
    intro 𝒜 ℬ 𝒞 _ _ _ F G K F' G' α β N f' g' w' hw' hg'
    have hβ : w' (K.obj (G.obj N)) ≫ β.hom.app N = β.hom.app N ≫ w' (G'.obj N) :=
      hw' (β.hom.app N)
    rw [CategoryTheory.Functor.map_comp, hg', Category.assoc, Category.assoc, hβ]
    simp only [Category.assoc]
  rw [dmModulePullbackHom_def, dmModulePullbackHom_def]
  exact aux (dmModulePullback p hX hD) (dmModulePullback q hX hD)
    (dmModulePullback k hD hT) (dmModulePullbackComp k p hT hD hX)
    (dmModulePullbackComp k q hT hD hX) f g w hw_nat hg

private theorem cocycle_heq_twist
    {𝒜 : Type*} [Category* 𝒜]
    {M₁ M₂ D₁ D₂ R₁ R₂ : 𝒜}
    (hdom : M₁ = D₁) (hmid : D₂ = R₁) (hcod : M₂ = R₂)
    (z₀ y₀ : ∀ N : 𝒜, N ⟶ N)
    (hz_nat : ∀ {U V : 𝒜} (f : U ⟶ V), z₀ U ≫ f = f ≫ z₀ V)
    {φm φm' : M₁ ⟶ M₂} {φd φd' : D₁ ⟶ D₂} {φr φr' : R₁ ⟶ R₂}
    (hbase : HEq φm (φd ≫ eqToHom hmid ≫ φr))
    (hm : φm' = φm ≫ (z₀ M₂ ≫ y₀ M₂))
    (hd : φd' = φd ≫ z₀ D₂)
    (hr : φr' = φr ≫ y₀ R₂) :
    HEq φm' (φd' ≫ eqToHom hmid ≫ φr') := by
  subst hdom hmid hcod
  rw [eqToHom_refl, Category.id_comp] at hbase ⊢
  have hbase' : φm = φd ≫ φr := eq_of_heq hbase
  apply heq_of_eq
  rw [hm, hd, hr, hbase']
  have hz : z₀ D₂ ≫ φr = φr ≫ z₀ M₂ := hz_nat φr
  simp only [Category.assoc, reassoc_of% hz]

private theorem dmUnitLaw_twist
    {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{0}} {t : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X) (a : DmStackGroupAction (G := G) X t)
    (hp : IsDeligneMumford (groupSchemeActionProduct G ⟨X, t⟩).X)
    (ht : IsDeligneMumford (tripDom (G := G) t))
    {B : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (b : DmStackModuleLinearization S G hX a hp ht B)
    (u : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, t⟩) hX hp).obj B ≅
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, t⟩) hX hp).obj B)
    (hU : (dmModulePullback a.unitMap hp hX).map u.hom =
      𝟙 ((dmModulePullback a.unitMap hp hX).obj
        ((dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, t⟩) hX hp).obj B))) :
    twoTermUnitLaw S G hX a hp (u.symm ≪≫ b.lin) := by
  apply twoTermUnitLaw_of_pullbackHom_heq_id hX a hp (u.symm ≪≫ b.lin)
  exact (heq_of_eq (dmModulePullbackHom_comp_left_id a.unitMap hX hp hX u b.lin.hom hU)).trans
    (twoTermUnitLaw_pullbackHom hX a hp b.lin b.unit)

private theorem twistFaceMaps {D T X : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hd : IsDeligneMumford D) (ht : IsDeligneMumford T)
    (m d r : StackInGroupoids.Hom T D) (p s : StackInGroupoids.Hom D X)
    (e₁ : Pseudofunctor.StrongTrans.vcomp m p = Pseudofunctor.StrongTrans.vcomp r p)
    (e₂ : Pseudofunctor.StrongTrans.vcomp m s = Pseudofunctor.StrongTrans.vcomp d s)
    (e₃ : Pseudofunctor.StrongTrans.vcomp d p = Pseudofunctor.StrongTrans.vcomp r s)
    {B : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (b : (dmModulePullback p hX hd).obj B ≅ (dmModulePullback s hX hd).obj B)
    (u : (dmModulePullback p hX hd).obj B ≅ (dmModulePullback p hX hd).obj B)
    (z₀ y₀ : ∀ N : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing T.toSchPseudofunctor)), N ⟶ N)
    (hz_nat : ∀ {U V : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing T.toSchPseudofunctor))}
      (f : U ⟶ V), z₀ U ≫ f = f ≫ z₀ V)
    (hy_nat : ∀ {U V : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing T.toSchPseudofunctor))}
      (f : U ⟶ V), y₀ U ≫ f = f ≫ y₀ V)
    (hD : (dmModulePullback d hd ht).map u.hom =
      z₀ ((dmModulePullback d hd ht).obj ((dmModulePullback p hX hd).obj B)))
    (hR : (dmModulePullback r hd ht).map u.hom =
      y₀ ((dmModulePullback r hd ht).obj ((dmModulePullback p hX hd).obj B)))
    (hM : (dmModulePullback m hd ht).map u.hom =
      z₀ ((dmModulePullback m hd ht).obj ((dmModulePullback p hX hd).obj B)) ≫
      y₀ ((dmModulePullback m hd ht).obj ((dmModulePullback p hX hd).obj B)))
    (hb : HEq (dmModulePullbackHom m ht hd hX b.inv)
      (dmModulePullbackHom d ht hd hX b.inv ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX ht).obj B) e₃) ≫
        dmModulePullbackHom r ht hd hX b.inv)) :
    HEq (dmModulePullbackHom m ht hd hX (b.inv ≫ u.hom))
      (dmModulePullbackHom d ht hd hX (b.inv ≫ u.hom) ≫
        eqToHom (congrArg (fun k => (dmModulePullback k hX ht).obj B) e₃) ≫
        dmModulePullbackHom r ht hd hX (b.inv ≫ u.hom)) := by
  have hzy_nat :
      ∀ {U V : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing T.toSchPseudofunctor))}
        (f : U ⟶ V), (z₀ U ≫ y₀ U) ≫ f = f ≫ (z₀ V ≫ y₀ V) := by
    intro U V f
    rw [Category.assoc, hy_nat f, ← Category.assoc, hz_nat f, Category.assoc]
  exact cocycle_heq_twist
    (congrArg (fun k => (dmModulePullback k hX ht).obj B) e₂)
    (congrArg (fun k => (dmModulePullback k hX ht).obj B) e₃)
    (congrArg (fun k => (dmModulePullback k hX ht).obj B) e₁)
    z₀ y₀ hz_nat hb
    (dmModulePullbackHom_comp_right_endo m ht hd hX b.inv u.hom (fun N => z₀ N ≫ y₀ N) hzy_nat hM)
    (dmModulePullbackHom_comp_right_endo d ht hd hX b.inv u.hom z₀ hz_nat hD)
    (dmModulePullbackHom_comp_right_endo r ht hd hX b.inv u.hom y₀ hy_nat hR)

private theorem dmCocycleLaw_twist
    {S : Scheme.{0}} {G : Over S} [GrpObj G]
    {X : StackInGroupoids.{0}} {t : StackInGroupoids.Hom X (schemeStack S)}
    (hX : IsDeligneMumford X) (a : DmStackGroupAction (G := G) X t)
    (hp : IsDeligneMumford (groupSchemeActionProduct G ⟨X, t⟩).X)
    (ht : IsDeligneMumford (tripDom (G := G) t))
    {B : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))}
    (b : DmStackModuleLinearization S G hX a hp ht B)
    (u : (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, t⟩) hX hp).obj B ≅
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, t⟩) hX hp).obj B)
    (z₀ y₀ : ∀ N : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (tripDom (G := G) t).toSchPseudofunctor)), N ⟶ N)
    (hz_nat : ∀ {U V : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (tripDom (G := G) t).toSchPseudofunctor))}
      (f : U ⟶ V), z₀ U ≫ f = f ≫ z₀ V)
    (hy_nat : ∀ {U V : SheafOfModules.{1} (ringCatSheaf (structureSheafCommRing (tripDom (G := G) t).toSchPseudofunctor))}
      (f : U ⟶ V), y₀ U ≫ f = f ≫ y₀ V)
    (hD : (dmModulePullback (Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker) hp ht).map u.hom =
      z₀ ((dmModulePullback (Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker) hp ht).obj
        ((dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, t⟩) hX hp).obj B)))
    (hR : (dmModulePullback a.faceDrop hp ht).map u.hom =
      y₀ ((dmModulePullback a.faceDrop hp ht).obj
        ((dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, t⟩) hX hp).obj B)))
    (hM : (dmModulePullback a.mulWhisker hp ht).map u.hom =
      z₀ ((dmModulePullback a.mulWhisker hp ht).obj
        ((dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, t⟩) hX hp).obj B)) ≫
      y₀ ((dmModulePullback a.mulWhisker hp ht).obj
        ((dmModulePullback (groupSchemeActionProjectionPseudofunctor G ⟨X, t⟩) hX hp).obj B))) :
    twoTermCocycleLaw S G hX a hp ht (u.symm ≪≫ b.lin) := by
  refine twoTermCocycleLaw_of_pullbackHom_heq hX a hp ht (u.symm ≪≫ b.lin)
    rfl rfl rfl rfl rfl (equivariantLinearization_hbq S G a)
    (θ := b.lin.inv ≫ u.hom) (heq_of_eq rfl) ?_
  exact twistFaceMaps hX hp ht a.mulWhisker (Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker)
    a.faceDrop (groupSchemeActionProjectionPseudofunctor G ⟨X, t⟩) a.smul
    (a.mulWhisker_snd.trans a.faceDrop_snd.symm) a.mul_smul (equivariantLinearization_hbq S G a)
    b.lin u z₀ y₀ hz_nat hy_nat hD hR hM
    (twoTermCocycleLaw_pullbackHom hX a hp ht b.lin rfl rfl rfl rfl rfl
      (equivariantLinearization_hbq S G a) (θ := b.lin.inv) HEq.rfl b.cocycle)

set_option backward.isDefEq.respectTransparency false in
set_option cleanup.letToHave false in
/-- For a smooth affine group of finite presentation acting on a complex DM stack with DM action and triple products, let c and z be natural automorphisms of the identity on modules over the action and triple products. Assume c pulls back to the identity on the unit, to z on the outer action face, and to z times the inner pullback on multiplication. Precomposing a linearization with the inverse of c again gives a linearization. -/
theorem dmOrbitTwist {X : StackOver (Spec (CommRingCat.of ℂ))}
    (hX : IsDeligneMumford X.X)
    (T : Grp (Over (Spec (.of ℂ))))
    [IsAffineHom T.X.hom] [Smooth T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (a : DmStackGroupAction (G := T.X) X.X X.toBase)
    (hp : IsDeligneMumford (groupSchemeActionProduct T.X X).X)
    (ht : IsDeligneMumford (tripDom (G := T.X) X.toBase)) :
    let S := Spec (CommRingCat.of ℂ)
    let R := ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor)
    let P := dmModulePullback (groupSchemeActionProjectionPseudofunctor T.X X) hX hp
    let A := dmModulePullback a.smul hX hp
    let L := DmStackModuleLinearization S T.X hX a hp ht
    let U := dmModulePullback a.unitMap hp hX
    let M := dmModulePullback a.mulWhisker hp ht
    let D := dmModulePullback (Pseudofunctor.StrongTrans.vcomp a.assoc a.actWhisker) hp ht
    let R' := dmModulePullback a.faceDrop hp ht
    let C := DifferentialStackModules (groupSchemeActionProduct T.X X).X
    let Z := DifferentialStackModules (tripDom (G := T.X) X.toBase)
    ∀ (c : 𝟭 C ≅ 𝟭 C) (z y : 𝟭 Z ≅ 𝟭 Z),
      (∀ N, U.map (c.hom.app N) = 𝟙 (U.obj N)) →
      (∀ N, D.map (c.hom.app N) = z.hom.app (D.obj N)) →
      (∀ N, R'.map (c.hom.app N) = y.hom.app (R'.obj N)) →
      (∀ N, M.map (c.hom.app N) = z.hom.app (M.obj N) ≫ y.hom.app (M.obj N)) →
      ∀ {B : DifferentialStackModules X.X} (b : L B),
        ∃ e : L B, e.lin.hom = c.inv.app (P.obj B) ≫ b.lin.hom := by
  rcases X with ⟨X₀, toBase⟩
  refine fun c z y hU hD hR' hM {B} b => ?_
  let u :
      (dmModulePullback (groupSchemeActionProjectionPseudofunctor T.X ⟨X₀, toBase⟩) hX hp).obj B ≅
        (dmModulePullback (groupSchemeActionProjectionPseudofunctor T.X ⟨X₀, toBase⟩) hX hp).obj B :=
    ⟨c.hom.app _, c.inv.app _, c.hom_inv_id_app _, c.inv_hom_id_app _⟩
  exact ⟨⟨u.symm ≪≫ b.lin,
    dmUnitLaw_twist hX a hp ht b u (hU _),
    dmCocycleLaw_twist hX a hp ht b u
      (fun N => z.hom.app N) (fun N => y.hom.app N)
      (fun f => (z.hom.naturality f).symm) (fun f => (y.hom.naturality f).symm)
      (hD _) (hR' _) (hM _)⟩, rfl⟩

end HodgeAtoms
