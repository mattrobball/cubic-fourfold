module

public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.modulePullbackTwoIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_composition_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.two_morphism_vertical_composition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_assoc.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.dmModulePullbackAdj.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api

/-!
# The mate of the comparison of module pullbacks around a square of stacks

In a 2-commutative square of Deligne-Mumford stacks, the two iterated module pullbacks are
canonically isomorphic. On underlying sheaves the mate of this isomorphism is the comparison of
iterated direct images on the small étale sites.
-/

public noncomputable section

open CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

/-- The mate of a composite of three comparisons of left adjoints, the last one inverted. -/
private theorem map_conjugate_comp₃ {A B E : Type*} [Category* A] [Category* B] [Category* E]
    {L₁ L₂ L₃ L₄ : A ⥤ B} {R₁ R₂ R₃ R₄ : B ⥤ A} (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂) (a₃ : L₃ ⊣ R₃)
    (a₄ : L₄ ⊣ R₄) (x : L₁ ≅ L₂) (y : L₂ ≅ L₃) (z : L₄ ≅ L₃) (T : A ⥤ E) (N : B)
    {p : T.obj (R₂.obj N) ⟶ T.obj (R₁.obj N)} {q : T.obj (R₃.obj N) ⟶ T.obj (R₂.obj N)}
    {r : T.obj (R₃.obj N) ≅ T.obj (R₄.obj N)}
    (hx : T.map ((conjugateIsoEquiv a₂ a₁ x).hom.app N) = p)
    (hy : T.map ((conjugateIsoEquiv a₃ a₂ y).hom.app N) = q)
    (hz : T.map ((conjugateIsoEquiv a₃ a₄ z).hom.app N) = r.hom) :
    T.map ((conjugateIsoEquiv a₄ a₁ (x ≪≫ y ≪≫ z.symm)).hom.app N) = r.inv ≫ q ≫ p := by
  subst hx hy
  have h₂ : r.inv = T.map ((conjugateIsoEquiv a₃ a₄ z).inv.app N) := by
    rw [← cancel_epi r.hom, Iso.hom_inv_id, ← hz, ← T.map_comp, Iso.hom_inv_id_app, T.map_id]
  have h₃ : (conjugateIsoEquiv a₄ a₁ (x ≪≫ y ≪≫ z.symm)).hom.app N =
      (conjugateEquiv a₄ a₃ z.inv).app N ≫ (conjugateEquiv a₃ a₂ y.hom).app N ≫
        (conjugateEquiv a₂ a₁ x.hom).app N := by
    have e₁ := conjugateEquiv_comp a₄ a₃ a₂ z.inv y.hom
    have e₂ := conjugateEquiv_comp a₄ a₂ a₁ (y.hom ≫ z.inv) x.hom
    rw [← e₁] at e₂
    have e₃ := NatTrans.congr_app e₂ N
    simp only [NatTrans.comp_app, Category.assoc] at e₃
    exact e₃.symm
  rw [h₂, h₃, T.map_comp, T.map_comp]
  rfl

/-- The direct-image part of a vertical composite is the composite of the direct-image parts. -/
private theorem isoTrans_beta {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}
    {f g h : Sheaf.RingedToposMorphism R S} (a : Sheaf.RingedToposMorphism.Iso f g)
    (b : Sheaf.RingedToposMorphism.Iso g h) :
    (Sheaf.RingedToposMorphism.Iso.trans a b).toGeometricIso.beta =
      a.toGeometricIso.beta ≪≫ b.toGeometricIso.beta := by
  rw [Sheaf.geometricIso_beta_eq_conjugate, Sheaf.geometricIso_beta_eq_conjugate a.toGeometricIso,
    Sheaf.geometricIso_beta_eq_conjugate b.toGeometricIso,
    Sheaf.RingedToposMorphism.Iso.trans_alpha]
  apply Iso.ext
  exact (conjugateEquiv_comp f.geometric.adj g.geometric.adj h.geometric.adj
    a.toGeometricIso.alpha.inv b.toGeometricIso.alpha.inv).symm

/-- The direct-image part of the inverse is the inverse of the direct-image part. -/
private theorem isoSymm_beta {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}
    {f g : Sheaf.RingedToposMorphism R S} (a : Sheaf.RingedToposMorphism.Iso f g) :
    (ringedToposIsoSymm a).toGeometricIso.beta = a.toGeometricIso.beta.symm := by
  rw [Sheaf.geometricIso_beta_eq_conjugate, Sheaf.geometricIso_beta_eq_conjugate a.toGeometricIso,
    ringedToposIsoSymm_alpha]
  rfl

/-- The mate of the comparison of module pullbacks given by a 2-morphism is, on underlying sheaves,
the comparison of direct images. -/
private theorem toSheaf_twoIso_conjugate {C D : Type (u + 1)} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [K.HasSheafCompose (forget₂ CommRingCat RingCat.{u + 1})]
    [HasWeakSheafify K AddCommGrpCat.{u + 1}] [K.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]
    {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}
    {f g : Sheaf.RingedToposMorphism R S} (t : Sheaf.RingedToposMorphism.Iso f g)
    (N : SheafOfModules.{u + 1} (ringCatSheaf S)) :
    (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (forget AddCommGrpCat.{u + 1})).map
          ((conjugateIsoEquiv (Sheaf.modulePullbackDirectImageAdjunction R S g)
            (Sheaf.modulePullbackDirectImageAdjunction R S f)
            (Sheaf.modulePullbackTwoIso.{u + 1} t)).hom.app N) =
      t.toGeometricIso.beta.inv.app ((SheafOfModules.toSheaf (ringCatSheaf S) ⋙
        sheafCompose K (forget AddCommGrpCat.{u + 1})).obj N) := by
  have h : conjugateIsoEquiv (Sheaf.modulePullbackDirectImageAdjunction R S g)
      (Sheaf.modulePullbackDirectImageAdjunction R S f) (Sheaf.modulePullbackTwoIso.{u + 1} t) =
        Sheaf.moduleDirectImageTwoIso t := by
    rw [Sheaf.modulePullbackTwoIso_def]
    exact Equiv.apply_symm_apply _ _
  rw [h]
  apply Sheaf.hom_ext
  ext U x
  rfl

/-- The mate of a comparison of left adjoints does not change when the functors and adjunctions are
replaced by equal ones. -/
private theorem map_conjugate_heq {A B E : Type*} [Category* A] [Category* B] [Category* E]
    {L₁ L₁' L₂ L₂' : A ⥤ B} {R₁ R₂ : B ⥤ A} (h₁ : L₁ = L₁') (h₂ : L₂ = L₂')
    {a₁ : L₁ ⊣ R₁} {a₁' : L₁' ⊣ R₁} {a₂ : L₂ ⊣ R₂} {a₂' : L₂' ⊣ R₂} {t : L₂ ≅ L₁} {t' : L₂' ≅ L₁'}
    (ha₁ : HEq a₁ a₁') (ha₂ : HEq a₂ a₂') (ht : HEq t t') (T : A ⥤ E) (N : B) :
    T.map ((conjugateIsoEquiv a₁ a₂ t).hom.app N) =
      T.map ((conjugateIsoEquiv a₁' a₂' t').hom.app N) := by
  subst h₁ h₂
  obtain rfl := eq_of_heq ha₁
  obtain rfl := eq_of_heq ha₂
  obtain rfl := eq_of_heq ht
  rfl

/-- The mate of the comparison of module pullbacks along two isomorphic morphisms of stacks. -/
private theorem toSheaf_dmTwoIso_conjugate {Y Z : StackInGroupoids.{u}}
    (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y) {k k' : StackInGroupoids.Hom Y Z}
    (c : @Iso (Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor) _ k k')
    (t : dmModulePullback k hZ hY ≅ dmModulePullback k' hZ hY)
    (ht : HEq t (Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposTwoCellIso hZ hY c)))
    (N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor))) :
    (SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing Z.toSchPseudofunctor)) ⋙
        sheafCompose (etaleTopology Z.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).map
        ((conjugateIsoEquiv (dmModulePullbackAdj k' hZ hY) (dmModulePullbackAdj k hZ hY)
          t).hom.app N) =
      (etaleRingedToposTwoCellIso hZ hY c).toGeometricIso.beta.inv.app
        ((SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) ⋙
          sheafCompose (etaleTopology Y.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj
            N) :=
  (map_conjugate_heq (dmModulePullback_def k' hZ hY) (dmModulePullback_def k hZ hY)
    (dmModulePullbackAdj_heq k' hZ hY) (dmModulePullbackAdj_heq k hZ hY) ht _ N).trans
    (toSheaf_twoIso_conjugate (etaleRingedToposTwoCellIso hZ hY c) N)

unseal dmModulePullback in
/-- The comparison of module pullbacks along two isomorphic morphisms of stacks is the one of the
induced morphisms of small étale topoi. -/
private theorem dmTwoIso_heq {Y Z : StackInGroupoids.{u}}
    (hZ : IsDeligneMumford Z) (hY : IsDeligneMumford Y) {k k' : StackInGroupoids.Hom Y Z}
    (c : @Iso (Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor) _ k k') :
    HEq (show dmModulePullback k hZ hY ≅ dmModulePullback k' hZ hY by
        unfold dmModulePullback
        exact Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposTwoCellIso hZ hY c))
      (Sheaf.modulePullbackTwoIso.{u + 1} (etaleRingedToposTwoCellIso hZ hY c)) :=
  HEq.rfl

/-- The mate of a composite of three comparisons of module pullbacks, whose mates are the comparisons
of direct images of three isomorphisms of ringed topoi. -/
private theorem toSheaf_square_conjugate {C D C' D' : Type (u + 1)} [SmallCategory C]
    [SmallCategory D] [SmallCategory C'] [SmallCategory D'] {J : GrothendieckTopology C}
    {K : GrothendieckTopology D} {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
    {R : Sheaf J CommRingCat.{u + 1}} {S : Sheaf K CommRingCat.{u + 1}}
    {R' : Sheaf J' CommRingCat.{u + 1}} {S' : Sheaf K' CommRingCat.{u + 1}}
    (f : Sheaf.RingedToposMorphism R S) (g : Sheaf.RingedToposMorphism S S')
    (h : Sheaf.RingedToposMorphism R R') (f' : Sheaf.RingedToposMorphism R' S')
    (k k' : Sheaf.RingedToposMorphism R S')
    (E₁ : Sheaf.RingedToposMorphism.Iso k (f.comp g)) (E : Sheaf.RingedToposMorphism.Iso k k')
    (E₂ : Sheaf.RingedToposMorphism.Iso k' (h.comp f'))
    {Lf : SheafOfModules.{u + 1} (ringCatSheaf R) ⥤ SheafOfModules.{u + 1} (ringCatSheaf S)}
    {Lg : SheafOfModules.{u + 1} (ringCatSheaf S) ⥤ SheafOfModules.{u + 1} (ringCatSheaf S')}
    {Lh : SheafOfModules.{u + 1} (ringCatSheaf R) ⥤ SheafOfModules.{u + 1} (ringCatSheaf R')}
    {Lf' : SheafOfModules.{u + 1} (ringCatSheaf R') ⥤ SheafOfModules.{u + 1} (ringCatSheaf S')}
    {Lk Lk' : SheafOfModules.{u + 1} (ringCatSheaf R) ⥤ SheafOfModules.{u + 1} (ringCatSheaf S')}
    (af : Lf ⊣ Sheaf.moduleDirectImage f) (ag : Lg ⊣ Sheaf.moduleDirectImage g)
    (ah : Lh ⊣ Sheaf.moduleDirectImage h) (af' : Lf' ⊣ Sheaf.moduleDirectImage f')
    (ak : Lk ⊣ Sheaf.moduleDirectImage k) (ak' : Lk' ⊣ Sheaf.moduleDirectImage k')
    (x : Lf ⋙ Lg ≅ Lk) (y : Lk ≅ Lk') (z : Lh ⋙ Lf' ≅ Lk')
    (N : SheafOfModules.{u + 1} (ringCatSheaf S'))
    (hx : (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (forget AddCommGrpCat.{u + 1})).map
          ((conjugateIsoEquiv ak (af.comp ag) x).hom.app N) =
      E₁.toGeometricIso.beta.hom.app ((SheafOfModules.toSheaf (ringCatSheaf S') ⋙
        sheafCompose K' (forget AddCommGrpCat.{u + 1})).obj N))
    (hy : (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (forget AddCommGrpCat.{u + 1})).map
          ((conjugateIsoEquiv ak' ak y).hom.app N) =
      E.toGeometricIso.beta.inv.app ((SheafOfModules.toSheaf (ringCatSheaf S') ⋙
        sheafCompose K' (forget AddCommGrpCat.{u + 1})).obj N))
    (hz : (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (forget AddCommGrpCat.{u + 1})).map
          ((conjugateIsoEquiv ak' (ah.comp af') z).hom.app N) =
      E₂.toGeometricIso.beta.hom.app ((SheafOfModules.toSheaf (ringCatSheaf S') ⋙
        sheafCompose K' (forget AddCommGrpCat.{u + 1})).obj N)) :
    (SheafOfModules.toSheaf (ringCatSheaf R) ⋙
        sheafCompose J (forget AddCommGrpCat.{u + 1})).map
          ((conjugateIsoEquiv (ah.comp af') (af.comp ag) (x ≪≫ y ≪≫ z.symm)).hom.app N) =
      (Sheaf.RingedToposMorphism.Iso.trans (ringedToposIsoSymm E₁)
        (Sheaf.RingedToposMorphism.Iso.trans E E₂)).toGeometricIso.beta.inv.app
          ((SheafOfModules.toSheaf (ringCatSheaf S') ⋙
            sheafCompose K' (forget AddCommGrpCat.{u + 1})).obj N) := by
  have h' := map_conjugate_comp₃ (af.comp ag) ak ak' (ah.comp af') x y z
    (SheafOfModules.toSheaf (ringCatSheaf R) ⋙ sheafCompose J (forget AddCommGrpCat.{u + 1})) N
    (r := E₂.toGeometricIso.beta.app ((SheafOfModules.toSheaf (ringCatSheaf S') ⋙
        sheafCompose K' (forget AddCommGrpCat.{u + 1})).obj N)) hx hy hz
  rw [isoTrans_beta, isoTrans_beta, isoSymm_beta]
  exact h'.trans (Category.assoc _ _ _).symm

/-- The comparison of the small étale topoi around a 2-commutative square of Deligne-Mumford
stacks. -/
abbrev etaleRingedToposSquareIso {F X F' X' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hF' : IsDeligneMumford F')
    (hX' : IsDeligneMumford X') (i : StackInGroupoids.Hom F X) (q : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (c : (g ≫ i : F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ i' ≫ q) :
    Sheaf.RingedToposMorphism.Iso
      ((inducedEtaleRingedToposMorphism i hX hF).comp (inducedEtaleRingedToposMorphism g hF hF'))
      ((inducedEtaleRingedToposMorphism q hX hX').comp
        (inducedEtaleRingedToposMorphism i' hX' hF')) :=
  Sheaf.RingedToposMorphism.Iso.trans
    (ringedToposIsoSymm (etaleRingedToposCompositionIso i g hX hF hF'))
    (Sheaf.RingedToposMorphism.Iso.trans (etaleRingedToposTwoCellIso hX hF' c)
      (etaleRingedToposCompositionIso q i' hX hX' hF'))

/-- The mate of the comparison of iterated module pullbacks around a 2-commutative square of
Deligne-Mumford stacks is, on underlying sheaves, the inverse of the comparison of iterated direct
images. -/
theorem toSheaf_dmModulePullbackSquare_conjugate {F X F' X' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hF' : IsDeligneMumford F')
    (hX' : IsDeligneMumford X') (i : StackInGroupoids.Hom F X) (q : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (c : (g ≫ i : F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ i' ≫ q)
    (N : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing F'.toSchPseudofunctor))) :
    (SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) ⋙
        sheafCompose (etaleTopology X.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).map
        ((conjugateIsoEquiv
          ((dmModulePullbackAdj q hX hX').comp (dmModulePullbackAdj i' hX' hF'))
          ((dmModulePullbackAdj i hX hF).comp (dmModulePullbackAdj g hF hF'))
          (dmModulePullbackComp g i hF' hF hX ≪≫
            (by
              unfold dmModulePullback
              exact Sheaf.modulePullbackTwoIso.{u + 1}
                (etaleRingedToposTwoCellIso hX hF' c)) ≪≫
            (dmModulePullbackComp i' q hF' hX' hX).symm)).hom.app N) =
      (etaleRingedToposSquareIso hF hX hF' hX' i q g i' c).toGeometricIso.beta.inv.app
        ((SheafOfModules.toSheaf (ringCatSheaf (structureSheafCommRing F'.toSchPseudofunctor)) ⋙
          sheafCompose (etaleTopology F'.toSchPseudofunctor) (forget AddCommGrpCat.{u + 1})).obj
            N) :=
  toSheaf_square_conjugate (inducedEtaleRingedToposMorphism i hX hF)
    (inducedEtaleRingedToposMorphism g hF hF') (inducedEtaleRingedToposMorphism q hX hX')
    (inducedEtaleRingedToposMorphism i' hX' hF')
    (inducedEtaleRingedToposMorphism (g.vcomp i) hX hF')
    (inducedEtaleRingedToposMorphism (i'.vcomp q) hX hF')
    (etaleRingedToposCompositionIso i g hX hF hF') (etaleRingedToposTwoCellIso hX hF' c)
    (etaleRingedToposCompositionIso q i' hX hX' hF')
    (dmModulePullbackAdj i hX hF) (dmModulePullbackAdj g hF hF') (dmModulePullbackAdj q hX hX')
    (dmModulePullbackAdj i' hX' hF') (dmModulePullbackAdj (g.vcomp i) hX hF')
    (dmModulePullbackAdj (i'.vcomp q) hX hF') (dmModulePullbackComp g i hF' hF hX) _
    (dmModulePullbackComp i' q hF' hX' hX) N
    (toSheaf_dmModulePullbackComp_conjugate g i hF' hF hX N)
    (toSheaf_dmTwoIso_conjugate (k := g.vcomp i) (k' := i'.vcomp q) hX hF' c _
      (dmTwoIso_heq (k := g.vcomp i) (k' := i'.vcomp q) hX hF' c) N)
    (toSheaf_dmModulePullbackComp_conjugate i' q hF' hX' hX N)

end HodgeAtoms
