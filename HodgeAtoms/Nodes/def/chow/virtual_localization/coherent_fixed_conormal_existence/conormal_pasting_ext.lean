module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.etale_square_pasting
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.linearization_public.dmConormalBaseChange
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.common_target_cocycle
import HodgeAtoms.Nodes.«def».chow.virtual_localization.coherent_fixed_conormal_existence.descent_compare
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_ringed_topos_two_cell_iso.api.etaleRingedToposTwoCellIso_trans
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.conormal_base_change_pasting
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.dmConormalBaseChangeRingMap.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.IsDmConormalBaseChange.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_two_cell_whisker_comp_alpha
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.iso_api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.comparison_helpers
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.inverse_image_two_morphism_comparison_hom_app
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.geometric_iso_from_inverse_image
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.ringed_topos_iso_symm.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback.module_pullback_coherence.coherence

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- Congruence in the base morphism `g` for `dmConormalBaseChange`. -/
theorem dmConormalBaseChange_congr_g
    {F X F' X' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    {g₁ g₂ : StackInGroupoids.Hom F' F} (hg : g₁ = g₂)
    (i' : StackInGroupoids.Hom F' X')
    (c : Cell(F', X; g₁.vcomp i, i'.vcomp f)) :
    dmConormalBaseChange hF hX hF' hX' i f g₁ i' c =
      (dmModulePullbackCongr hF hF' hg).hom.app (dmConormalModule i hX hF) ≫
        dmConormalBaseChange hF hX hF' hX' i f g₂ i'
          (eqToIso (congrArg (fun k => k.vcomp i) hg.symm) ≪≫ c) := by
  subst hg
  rw [dmModulePullbackCongr_hom_app, eqToHom_refl, Category.id_comp, eqToIso_refl, Iso.refl_trans]

section RingMap

open CategoryTheory.Sheaf CategoryTheory.Sheaf.RingedToposMorphism

universe w

/-- An invertible 2-morphism of geometric morphisms is determined by its inverse-image part. -/
private theorem geometricIso_eq_of_alpha_eq {C D : Type w} [Category.{w} C] [Category.{w} D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D} {f g : GeometricMorphism J K}
    (s t : GeometricMorphism.Iso f g) (h : s.alpha = t.alpha) : s = t := by
  have hs := Sheaf.geometricIso_beta_eq_conjugate s
  have ht := Sheaf.geometricIso_beta_eq_conjugate t
  cases s
  cases t
  dsimp only at h
  subst h
  obtain rfl := hs.trans ht.symm
  rfl

/-- Moving a map past a commuting square. -/
private theorem comp_slide {T : Type*} [Category* T] {A₁ A₂ A₃ A₄ A₅ A₆ : T} {u : A₁ ⟶ A₂}
    {w : A₂ ⟶ A₃} {p : A₂ ⟶ A₄} {p' : A₃ ⟶ A₅} {q : A₄ ⟶ A₅} {s' : A₅ ⟶ A₆} {s : A₄ ⟶ A₆}
    {v : A₁ ⟶ A₃} (hv : v = u ≫ w) (hw : w ≫ p' = p ≫ q) (hs : q ≫ s' = s) :
    u ≫ p ≫ s = v ≫ p' ≫ s' := by
  subst hv
  subst hs
  rw [Category.assoc, ← Category.assoc w, hw, Category.assoc]

/-- The base ring map of a square of ringed topoi does not change if the second side `h₁` is
replaced along a 2-isomorphism `h₁ ≅ h₂`. -/
private theorem squareBaseRingMap_congr_side
    {C D C' D' : Type w} [Category.{w} C] [Category.{w} D] [Category.{w} C'] [Category.{w} D']
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    {J' : GrothendieckTopology C'} {K' : GrothendieckTopology D'}
    {R : Sheaf J CommRingCat.{w}} {S : Sheaf K CommRingCat.{w}}
    {R' : Sheaf J' CommRingCat.{w}} {S' : Sheaf K' CommRingCat.{w}}
    (f : RingedToposMorphism R S) (f' : RingedToposMorphism R' S')
    {h₁ h₂ : RingedToposMorphism R R'} (g : RingedToposMorphism S S')
    (t : RingedToposMorphism.Iso h₁ h₂)
    (e₁ : RingedToposMorphism.Iso (f.comp g) (h₁.comp f'))
    (e₂ : RingedToposMorphism.Iso (f.comp g) (h₂.comp f'))
    (H : e₂.toGeometricIso.alpha = e₁.toGeometricIso.alpha ≪≫
      Functor.isoWhiskerRight t.toGeometricIso.alpha f'.geometric.L) :
    (squareBaseRingMap f f' h₁ g e₁).1 = (squareBaseRingMap f f' h₂ g e₂).1 := by
  let W : GeometricMorphism.Iso (GeometricMorphism.comp h₁.geometric f'.geometric)
      (GeometricMorphism.comp h₂.geometric f'.geometric) :=
    geometricIsoFromInverseImage (Functor.isoWhiskerRight t.toGeometricIso.alpha f'.geometric.L)
  have hW : W.alpha = Functor.isoWhiskerRight t.toGeometricIso.alpha f'.geometric.L :=
    (geometricIsoFromInverseImage_projections
      (f := GeometricMorphism.comp h₁.geometric f'.geometric)
      (g := GeometricMorphism.comp h₂.geometric f'.geometric)
      (Functor.isoWhiskerRight t.toGeometricIso.alpha f'.geometric.L)).1
  have he : e₂.toGeometricIso =
      geometricIsoFromInverseImage (e₁.toGeometricIso.alpha ≪≫ W.alpha) :=
    geometricIso_eq_of_alpha_eq _ _ (H.trans ((congrArg (e₁.toGeometricIso.alpha ≪≫ ·) hW.symm).trans
      (geometricIsoFromInverseImage_projections (e₁.toGeometricIso.alpha ≪≫ W.alpha)).1.symm))
  have hv : (inverseImageTwoMorphismComparison e₂.toGeometricIso).hom.app R =
      (inverseImageTwoMorphismComparison e₁.toGeometricIso).hom.app R ≫
        (inverseImageTwoMorphismComparison W).hom.app R :=
    (congrArg (fun z => (inverseImageTwoMorphismComparison z).hom.app R) he).trans
      (congrArg (fun z => z.hom.app R)
        (twoMorphismComparisonFunctoriality.2 _ _ _ e₁.toGeometricIso W))
  have hw := inverseImageCompositionComparison_whiskerRight (g := f'.geometric) t.toGeometricIso R
  have hs : (ringedInverseImage f'.geometric).map
        ((inverseImageTwoMorphismComparison t.toGeometricIso).hom.app R) ≫
        (ringedInverseImage f'.geometric).map h₂.structureMap =
      (ringedInverseImage f'.geometric).map h₁.structureMap :=
    ((ringedInverseImage f'.geometric).map_comp _ _).symm.trans
      (congrArg (fun z => (ringedInverseImage f'.geometric).map z) t.structureMap_compat)
  rw [squareBaseRingMap_val, squareBaseRingMap_val]
  exact congrArg (_ ≫ ·) (comp_slide hv hw hs)

end RingMap

/-- The ring map of a square does not change if the map `f₁` is replaced along a 2-isomorphism with
a composite `m ≫ k`. -/
theorem dmConormalBaseChangeRingMap_congr_f
    {F X F' X' Y : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X') (hY : IsDeligneMumford Y)
    (i : StackInGroupoids.Hom F X) {f₁ : StackInGroupoids.Hom X' X}
    {m : StackInGroupoids.Hom X' Y} {k : StackInGroupoids.Hom Y X}
    (η : Cell(X', X; f₁, m.vcomp k))
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (c : Cell(F', X; g.vcomp i, i'.vcomp f₁)) :
    dmConormalBaseChangeRingMap hF hX hF' hX' i f₁ g i' c =
      dmConormalBaseChangeRingMap hF hX hF' hX' i (m.vcomp k) g i'
        (c ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i' η) := by
  rw [dmConormalBaseChangeRingMap_eq_squareBaseRingMap,
    dmConormalBaseChangeRingMap_eq_squareBaseRingMap]
  refine squareBaseRingMap_congr_side _ _ _ (etaleRingedToposTwoCellIso hX hX' η) _ _ ?_
  have h := etaleTwoCellWhiskerComp_alpha hX hX' hY hF' k m i' η
  simp only [etaleRingedToposSquareIso, etaleRingedToposTwoCellIso_trans,
    Sheaf.RingedToposMorphism.Iso.trans_alpha, Iso.trans_assoc]
  rw [← h]

/-- The map of conormal modules induced by a square does not change if the map `f₁` is replaced
along a 2-isomorphism with a composite `m ≫ k`. -/
theorem dmConormalBaseChange_congr_f
    {F X F' X' Y : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X') (hY : IsDeligneMumford Y)
    (i : StackInGroupoids.Hom F X) {f₁ : StackInGroupoids.Hom X' X}
    {m : StackInGroupoids.Hom X' Y} {k : StackInGroupoids.Hom Y X}
    (η : Cell(X', X; f₁, m.vcomp k))
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (c : Cell(F', X; g.vcomp i, i'.vcomp f₁)) :
    dmConormalBaseChange hF hX hF' hX' i f₁ g i' c =
      dmConormalBaseChange hF hX hF' hX' i (m.vcomp k) g i'
        (c ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i' η) := by
  refine (existsUnique_isDmConormalBaseChange hF hX hF' hX' i (m.vcomp k) g i'
    (c ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i' η)).unique ?_
    (dmConormalBaseChange_spec hF hX hF' hX' i (m.vcomp k) g i'
      (c ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i' η))
  refine isDmConormalBaseChange_of_app_dmConormalClass fun V V' a x x' hx => ?_
  rw [← dmConormalBaseChangeRingMap_congr_f hF hX hF' hX' hY i η g i' c] at hx
  exact (dmConormalBaseChange_spec hF hX hF' hX' i f₁ g i' c).app_dmConormalClass V V' a x x' hx

/-- Two pasted squares that differ by a 2-isomorphism of the lower maps and an equality of the
upper maps induce the same map of conormal modules. -/
theorem dmConormalBaseChange_compare
    {F X D X' T X'' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hD : IsDeligneMumford D)
    (hX' : IsDeligneMumford X') (hT : IsDeligneMumford T) (hX'' : IsDeligneMumford X'')
    (i : StackInGroupoids.Hom F X) (q : StackInGroupoids.Hom D F) (j : StackInGroupoids.Hom D X')
    {k₁ k₂ : StackInGroupoids.Hom X' X}
    (c₁ : Cell(D, X; q.vcomp i, j.vcomp k₁)) (c₂ : Cell(D, X; q.vcomp i, j.vcomp k₂))
    {m r : StackInGroupoids.Hom T D} {m' r' : StackInGroupoids.Hom X'' X'}
    (i'' : StackInGroupoids.Hom T X'')
    (c₁' : Cell(T, X'; m.vcomp j, i''.vcomp m')) (c₂' : Cell(T, X'; r.vcomp j, i''.vcomp r'))
    (e : m.vcomp q = r.vcomp q) (η : Cell(X'', X; m'.vcomp k₁, r'.vcomp k₂))
    (hcell : eqToIso (congrArg (fun k => k.vcomp i) e.symm) ≪≫ pasteSquareCells c₁ c₁' ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i'' η = pasteSquareCells c₂ c₂') :
    (dmModulePullbackComp m q hT hD hF).inv.app (dmConormalModule i hX hF) ≫
        (dmModulePullback m hD hT).map (dmConormalBaseChange hF hX hD hX' i k₁ q j c₁) ≫
          dmConormalBaseChange hD hX' hT hX'' j m' m i'' c₁' =
      (dmModulePullbackCongr hF hT e).hom.app (dmConormalModule i hX hF) ≫
        (dmModulePullbackComp r q hT hD hF).inv.app (dmConormalModule i hX hF) ≫
          (dmModulePullback r hD hT).map (dmConormalBaseChange hF hX hD hX' i k₂ q j c₂) ≫
            dmConormalBaseChange hD hX' hT hX'' j r' r i'' c₂' := by
  rw [dmConormalBaseChange_comp, dmConormalBaseChange_comp,
    dmConormalBaseChange_congr_f hF hX hT hX'' hX' i η,
    dmConormalBaseChange_congr_g hF hX hT hX'' i (r'.vcomp k₂) e, hcell]

/-- The base change of conormal modules for the lower square is an isomorphism if those for the
upper and the pasted square are. -/
theorem isIso_dmConormalBaseChange_of_paste
    {F X D X' T X'' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hD : IsDeligneMumford D)
    (hX' : IsDeligneMumford X') (hT : IsDeligneMumford T) (hX'' : IsDeligneMumford X'')
    (i : StackInGroupoids.Hom F X) (k : StackInGroupoids.Hom X' X) (q : StackInGroupoids.Hom D F)
    (j : StackInGroupoids.Hom D X') (m' : StackInGroupoids.Hom X'' X')
    (m : StackInGroupoids.Hom T D) (i'' : StackInGroupoids.Hom T X'')
    (c : Cell(D, X; q.vcomp i, j.vcomp k)) (c' : Cell(T, X'; m.vcomp j, i''.vcomp m'))
    (h₁ : IsIso (dmConormalBaseChange hF hX hD hX' i k q j c))
    (h₂ : IsIso (dmConormalBaseChange hF hX hT hX'' i (m'.vcomp k) (m.vcomp q) i''
      (pasteSquareCells c c'))) :
    IsIso (dmConormalBaseChange hD hX' hT hX'' j m' m i'' c') := by
  rw [← dmConormalBaseChange_comp hF hX hD hX' hT hX'' i k q j m' m i'' c c'] at h₂
  have h₃ := IsIso.of_isIso_comp_left ((dmModulePullbackComp m q hT hD hF).inv.app
    (dmConormalModule i hX hF)) ((dmModulePullback m hD hT).map
      (dmConormalBaseChange hF hX hD hX' i k q j c) ≫ dmConormalBaseChange hD hX' hT hX'' j m' m i'' c')
  exact IsIso.of_isIso_comp_left ((dmModulePullback m hD hT).map
    (dmConormalBaseChange hF hX hD hX' i k q j c)) _

/-- The quotient of the two base changes of conormal modules pulls back to the identity along a
map on which the two squares agree. -/
theorem map_dmConormalBaseChange_quotient_eq_id
    {F X D X' T X'' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X) (hD : IsDeligneMumford D)
    (hX' : IsDeligneMumford X') (hT : IsDeligneMumford T) (hX'' : IsDeligneMumford X'')
    (i : StackInGroupoids.Hom F X) (q : StackInGroupoids.Hom D F) (j : StackInGroupoids.Hom D X')
    (p a : StackInGroupoids.Hom X' X)
    (before : Cell(D, X; q.vcomp i, j.vcomp p)) (after : Cell(D, X; q.vcomp i, j.vcomp a))
    (v : StackInGroupoids.Hom T D) (v' : StackInGroupoids.Hom X'' X')
    (i'' : StackInGroupoids.Hom T X'') (cv : Cell(T, X'; v.vcomp j, i''.vcomp v'))
    (η : Cell(X'', X; v'.vcomp a, v'.vcomp p))
    (hcell : pasteSquareCells after cv ≪≫ Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) i'' η =
      pasteSquareCells before cv)
    [IsIso (dmConormalBaseChange hF hX hD hX' i p q j before)]
    [IsIso (dmConormalBaseChange hF hX hD hX' i a q j after)]
    [IsIso (dmConormalBaseChange hD hX' hT hX'' j v' v i'' cv)] :
    (dmModulePullback v hD hT).map
      (asIso (dmConormalBaseChange hF hX hD hX' i p q j before) ≪≫
        (asIso (dmConormalBaseChange hF hX hD hX' i a q j after)).symm).hom = 𝟙 _ := by
  have h := dmConormalBaseChange_compare hF hX hD hX' hT hX'' i q j after before i'' cv cv rfl η
    ((Iso.refl_trans _).trans hcell)
  rw [dmModulePullbackCongr_hom_app, eqToHom_refl, Category.id_comp, cancel_epi] at h
  exact map_trans_symm_hom_eq_id _ _ _ (dmConormalBaseChange hD hX' hT hX'' j v' v i'' cv) h.symm

end HodgeAtoms
