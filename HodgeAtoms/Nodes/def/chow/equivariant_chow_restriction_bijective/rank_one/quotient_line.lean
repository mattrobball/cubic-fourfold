module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Analysis.Complex.Basic
public import HodgeAtoms.Nodes.«def».chow.equivariant_chow_character_totspace
public import HodgeAtoms.Nodes.«def».chow.torus_character_line.action
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.conormal_surjection_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map
public import HodgeAtoms.Nodes.«def».stack_layer.stack_points_map
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.representable_open_immersion
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.equiv_points
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.quotient_line_snd
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.quotient_points
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.scheme_maps
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_restriction_bijective.rank_one.unit_line
import HodgeAtoms.Nodes.Concepts.torsor_total_space_classifying_square
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_character_affine_line.api
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.cartesian_transport
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open
import HodgeAtoms.Nodes.«def».chow.eg_triple_chow_pullbacks.scheme_quotient_open_torsor
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_torsor_comparison.torsor_atlas_trivialize
import HodgeAtoms.Nodes.«def».chow.scheme_action_equivariant_chow_stack
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus
import HodgeAtoms.Nodes.«def».chow.virtual_localization.rank_locus.restriction.open_quotient
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.trivial_torsor
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_forget.map_forget.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_scheme
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.api
import HodgeAtoms.Nodes.«def».stack_layer.torsor_classifying_map
import HodgeAtoms.Nodes.«def».stack_layer.proper_dm_stack_betti_cycle_class.image_reference.points_map
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.open_immersion_precomp_equiv
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.principal_divisor_pushforward.generically_finite_image.birational_alg_space_principal_divisor_pushforward.normalization_open.scheme_open_from_projection.open_immersion_postcompose_equiv

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open MonoidalCategory CartesianMonoidalCategory
open scoped Bicategory MonObj Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin 1))
local notation "BT" => quotientStackOver (Grp.X T) (Over.mk (𝟙 S))
local notation "A1" => (Over.mk (AffineSpace (ULift (Fin 1)) S ↘ S) : Over S)
local notation "split" => Iso.symm (splitTorusOverSpecIso ℂ (ULift (Fin 1)))
local notation "χ₀" => (Finsupp.single (⟨0⟩ : ULift (Fin 1)) (1 : ℤ))
local notation "coord" => AffineSpace.coord (Spec (CommRingCat.of ℂ)) (⟨0⟩ : ULift (Fin 1))
local notation "Pt" => equivariantChowPoint (k := ℂ) 1
local notation "Ln" => equivariantChowCharacterAffineLine (k := ℂ) (r := 1) χ₀

/-- A map in a bicategory is recovered from its transport along equalities of its ends. -/
theorem nonempty_iso_of_eqToHom_conj {B : Type*} [Bicategory B] {a a' b b' : B} (h : a = a')
    (h' : b = b') (z : a ⟶ b) (w : a' ⟶ b') (e : eqToHom h.symm ≫ z ≫ eqToHom h' ≅ w) :
    Nonempty (z ≅ eqToHom h ≫ w ≫ eqToHom h'.symm) := by
  subst h
  subst h'
  let c : ∀ x : a ⟶ b, 𝟙 a ≫ x ≫ 𝟙 b ≅ x := fun x => λ_ _ ≪≫ ρ_ _
  exact ⟨(c z).symm ≪≫ e ≪≫ (c w).symm⟩

/-- The trivial torsor of the one-dimensional torus over the base point, with its unit section and
an equivariant open immersion of its total space onto the locus of the affine line where the
coordinate is invertible. -/
theorem exists_unitLine_torsor :
    letI := characterAct split χ₀
    ∃ (N : QuotientStackObj (T).X (Over.mk (𝟙 S)) (Over.mk (𝟙 S))) (s : Over.mk (𝟙 S) ⟶ N.E),
      letI := N.act
      ∃ (o : N.E ⟶ A1) (_ : IsModHom (T).X o), s ≫ N.π = 𝟙 _ ∧ IsOpenImmersion o.left ∧
        IsSeparated N.E.hom ∧ LocallyOfFiniteType N.E.hom ∧ QuasiCompact N.E.hom ∧
        ∀ x ∈ (AffineSpace (ULift (Fin 1)) S).basicOpen coord, x ∈ Set.range o.left := by
  letI actA := characterAct split χ₀
  letI actP : ModObj (T).X (Over.mk (𝟙 S)) := ModObj.trivialAction _ _
  have hs : Smooth (T).X.hom := splitTorus_smooth 1
  have ha : IsAffineHom (T).X.hom := splitTorus_isAffineHom 1
  obtain ⟨o, ho, hoo, hr⟩ := exists_unitLine_orbit
  obtain ⟨htor, -, hsec, -⟩ := trivialTorsor_isFppfGTorsor (T).X (Over.mk (𝟙 S))
  letI actF : ModObj (T).X ((T).X ⊗ Over.mk (𝟙 S)) := TauCeti.freeModObj (T).X (Over.mk (𝟙 S))
  have hiso : IsIso (fst (T).X (Over.mk (𝟙 S))) := by
    refine ⟨lift (𝟙 _) (Over.mkIdTerminal.from _), ?_, lift_fst _ _⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
    · exact Over.mkIdTerminal.hom_ext _ _
  have hisol : IsIso (fst (T).X (Over.mk (𝟙 S))).left :=
    inferInstanceAs (IsIso ((Over.forget S).map (fst (T).X (Over.mk (𝟙 S)))))
  have hE : ((T).X ⊗ Over.mk (𝟙 S)).hom = (fst (T).X (Over.mk (𝟙 S))).left ≫ (T).X.hom :=
    (Over.w (fst (T).X (Over.mk (𝟙 S)))).symm
  have hmod : IsModHom (T).X (fst (T).X (Over.mk (𝟙 S)) ≫ o) := by
    constructor
    have h1 : γ[(T).X, (T).X ⊗ Over.mk (𝟙 S)] ≫ fst (T).X (Over.mk (𝟙 S)) =
        ((T).X ◁ fst (T).X (Over.mk (𝟙 S))) ≫ μ[(T).X] := by
      rw [TauCeti.freeMod_smul, Category.assoc, whiskerRight_fst, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp
    have h2 : μ[(T).X] ≫ o = ((T).X ◁ o) ≫ γ[(T).X, A1] := ho.smul_hom
    rw [← Category.assoc, h1, Category.assoc, h2, ← Category.assoc]
    exact congrArg (fun z => z ≫ γ[(T).X, A1])
      (MonoidalCategory.whiskerLeft_comp (T).X (fst (T).X (Over.mk (𝟙 S))) o).symm
  let N : QuotientStackObj (T).X (Over.mk (𝟙 S)) (Over.mk (𝟙 S)) :=
    { E := (T).X ⊗ Over.mk (𝟙 S)
      π := snd _ _
      act := actF
      isTorsor := htor
      eps := snd _ _
      isEquivariant := ⟨Over.mkIdTerminal.hom_ext _ _⟩ }
  refine ⟨N, lift (toUnit _ ≫ η[(T).X]) (𝟙 _), fst _ _ ≫ o, hmod, hsec, ?_, ?_, ?_, ?_, ?_⟩
  · change IsOpenImmersion ((fst (T).X (Over.mk (𝟙 S))).left ≫ o.left)
    infer_instance
  · change IsSeparated ((T).X ⊗ Over.mk (𝟙 S)).hom
    rw [hE]
    infer_instance
  · change LocallyOfFiniteType ((T).X ⊗ Over.mk (𝟙 S)).hom
    rw [hE]
    infer_instance
  · change QuasiCompact ((T).X ⊗ Over.mk (𝟙 S)).hom
    rw [hE]
    infer_instance
  · intro x hx
    have hx' : x ∈ (Set.range o.left : Set (AffineSpace (ULift (Fin 1)) S)) := by
      rw [hr]
      exact hx
    obtain ⟨y, hy⟩ := hx'
    obtain ⟨z, hz⟩ := (fst (T).X (Over.mk (𝟙 S))).left.surjective y
    refine ⟨z, ?_⟩
    change ((fst (T).X (Over.mk (𝟙 S))).left ≫ o.left) z = x
    rw [Scheme.Hom.comp_apply, hz, hy]

/-- A point of the classifying stack is universal if it pulls the classifying map of every torsor
back to the total space of the torsor. In the quotient of the affine line by the torus acting by
its generating character there is such a point, embedded as an open substack, and every other point
of the quotient lies on the image of any equivariant section of the line. -/
theorem exists_unitLine_quotient_point :
    ∃ (t₀ : StackInGroupoids.Hom (schemeStack S) (BT).X)
      (j : StackInGroupoids.Hom (schemeStack S) (stackActionQuotient T (Ln).stack (Ln).action).X),
      (∀ {B : Over S} (P : QuotientStackObj (T).X (Over.mk (𝟙 S)) B)
        (c : StackInGroupoids.Hom (schemeStack B.left) (BT).X),
        Nonempty ((c.app ⟨op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩ ≅
          (show (BT).X.toSchPseudofunctor.obj ⟨op B.left⟩ from SliceExtension.mk B.hom P)) →
        IsTwoCartesian (schemeStackMap P.E.hom) (schemeStackMap P.π.left) t₀ c) ∧
      representableOpenImmersion _ _ j ∧
      Nonempty (@Iso ((schemeStack S).toSchPseudofunctor ⟶ (BT).X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (j.vcomp (stackActionQuotientForget T (Ln).stack (Ln).action).left) t₀) ∧
      ∀ (z : (Pt).action.action ⟶ (Ln).action.action) (c),
        c ∈ Set.range (stackPointsMap (equivariantQuotientMap Pt Ln z)) ∨
          c ∈ Set.range (stackPointsMap j) := by
  letI actA := characterAct split χ₀
  letI actP : ModObj (T).X (Over.mk (𝟙 S)) := ModObj.trivialAction _ _
  have hs : Smooth (T).X.hom := splitTorus_smooth 1
  have ha : IsAffineHom (T).X.hom := splitTorus_isAffineHom 1
  have hf : Flat (T).X.hom := splitTorus_flat 1
  have hp : LocallyOfFinitePresentation (T).X.hom := splitTorus_locallyOfFinitePresentation 1
  obtain ⟨N, s, o, ho, hsec, hoo, hNs, hNf, hNq, hcov⟩ := exists_unitLine_torsor
  letI actN := N.act
  obtain ⟨X, A, hX, hA, -⟩ := stackActionQuotient_ofScheme T N.E
  have hXD := representedSliceDMFiniteType N.E X hX
  have hLA := equivariantChowCharacterAffineLine_action_action (k := ℂ) (r := 1) χ₀
  have hLX := equivariantChowCharacterAffineLine_stack_val (k := ℂ) (r := 1) χ₀
  obtain ⟨c₀, hc₀⟩ := torsor_classifyingMap_exists (T).X (Over.mk (𝟙 S)) N
  obtain ⟨e, he, ⟨i⟩⟩ := quotientStack_openTorsor_equiv T (Over.mk (𝟙 S)) N X A hA c₀ hc₀
  let t₀ : StackInGroupoids.Hom (schemeStack S) (BT).X := c₀.left
  let e₀ : StackInGroupoids.Hom (schemeStack S) (stackActionQuotient T X A).X := e.left
  have he₀ : e₀.IsFiberwiseEquiv := he
  let f : A.action ⟶ (Ln).action.action :=
    eqToHom hA ≫ schemeActionMapStrongTrans T o ≫ eqToHom hLA.symm
  let F : StackInGroupoids.Hom (stackActionQuotient T X A).X
      (stackActionQuotient T (Ln).stack (Ln).action).X :=
    (stackActionQuotientMap T X (Ln).stack A (Ln).action f).left
  have hF : representableOpenImmersion _ _ F :=
    representableOpenImmersion_equivariantQuotientMap (k := ℂ) (r := 1) (F := ⟨X, A, hXD⟩)
      (X := Ln) f (coherentActionUnderlyingMap_openImmersion T o X (Ln).stack A (Ln).action
        hX hLX hA hLA f rfl)
  obtain ⟨i'⟩ := stackActionQuotientMap_forget_iso T X (Ln).stack A (Ln).action f
  refine ⟨t₀, e₀.vcomp F, ?_, ?_, ⟨?_⟩, ?_⟩
  · intro B P c hc
    exact torsor_total_isTwoCartesian (T).X P c hc N s hsec t₀ hc₀
  · exact representableOpenImmersion_vcomp_of_isFiberwiseEquiv e₀ he₀ F hF
  · exact Bicategory.associator (B := SchPseudofunctor.{0}) e₀ F
        (stackActionQuotientForget T (Ln).stack (Ln).action).left ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) e₀ i' ≪≫ i
  · intro z c
    obtain ⟨t, ht, H⟩ := exists_schemeQuotient_points T (Ln).stack (Ln).action hLX hLA (Ln).isDM.1
    obtain ⟨x, rfl⟩ := ht c
    by_cases hx : x ∈ (AffineSpace (ULift (Fin 1)) S).basicOpen coord
    · right
      obtain ⟨y, hy⟩ := H o X A hX hA hXD.1 f rfl x (hcov x hx)
      obtain ⟨w, rfl⟩ := (stackPointsMap_bijective_of_isFiberwiseEquiv e₀ he₀).2 y
      exact ⟨w, (stackPointsMap_vcomp_apply e₀ F w).trans hy⟩
    · left
      obtain ⟨hPX, hPA, -⟩ := Classical.choose_spec (equivariantChowPoint_exists (k := ℂ) 1)
      change (Pt).stack.val = _ at hPX
      change (Pt).action.action = _ at hPA
      obtain ⟨v, hv, ⟨iv⟩⟩ := exists_equivariant_map_of_schemeActionPoints T
        (eqToHom hPA.symm ≫ z ≫ eqToHom hLA)
      let g : (Pt).action.action ⟶ (Ln).action.action :=
        eqToHom hPA ≫ schemeActionMapStrongTrans T v ≫ eqToHom hLA.symm
      have hg : Nonempty (z ≅ g) := nonempty_iso_of_eqToHom_conj hPA hLA z _ iv
      obtain ⟨ig⟩ := hg
      have h := H v (Pt).stack (Pt).action hPX hPA (Pt).isDM.1 g rfl x
        (unitLine_zero_of_equivariant v hv x hx)
      rwa [← stackPointsMap_eq_of_nonempty_iso
        (stackActionQuotientMap_congr T (Pt).stack (Ln).stack (Pt).action (Ln).action z g ig)] at h

/-- The quotient by the torus of the line on which it acts by its generating character contains a
universal point of the classifying stack as an open substack, and all its other points lie on the
zero section. -/
theorem exists_characterLine_quotient_point :
    let L := equivariantChowCharacterTotSpace Pt χ₀
    ∃ (t₀ : StackInGroupoids.Hom (schemeStack S) (BT).X)
      (j : StackInGroupoids.Hom (schemeStack S) (stackActionQuotient T L.stack L.action).X),
      (∀ {B : Over S} (P : QuotientStackObj (T).X (Over.mk (𝟙 S)) B)
        (c : StackInGroupoids.Hom (schemeStack B.left) (BT).X),
        Nonempty ((c.app ⟨op B.left⟩).toFunctor.obj ⟨⟨𝟙 B.left⟩⟩ ≅
          (show (BT).X.toSchPseudofunctor.obj ⟨op B.left⟩ from SliceExtension.mk B.hom P)) →
        IsTwoCartesian (schemeStackMap P.E.hom) (schemeStackMap P.π.left) t₀ c) ∧
      representableOpenImmersion _ _ j ∧
      Nonempty (@Iso ((schemeStack S).toSchPseudofunctor ⟶ (BT).X.toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (j.vcomp (stackActionQuotientForget T L.stack L.action).left) t₀) ∧
      ∀ c, c ∈ Set.range (stackPointsMap (equivariantQuotientMap Pt L
          (equivariantChowCharacterTotSpaceZero Pt χ₀))) ∨ c ∈ Set.range (stackPointsMap j) := by
  dsimp only
  obtain ⟨t₀, j, hc, hj, ⟨i⟩, hcov⟩ := exists_unitLine_quotient_point
  let L := equivariantChowCharacterTotSpace Pt χ₀
  let snd := equivariantChowCharacterTotSpaceSnd Pt χ₀
  let zero := equivariantChowCharacterTotSpaceZero Pt χ₀
  let R := equivariantQuotientMap L Ln snd
  have hR : R.IsFiberwiseEquiv := isFiberwiseEquiv_characterTotSpaceSnd_point χ₀
  obtain ⟨R', hR', ⟨i₁⟩, -⟩ := StackOver.exists_inverse_of_isFiberwiseEquiv
    (stackActionQuotientMap T L.stack (Ln).stack L.action (Ln).action snd) hR
  let Q : StackInGroupoids.Hom (stackActionQuotient T (Ln).stack (Ln).action).X
    (stackActionQuotient T L.stack L.action).X := R'.left
  let qL := (stackActionQuotientForget T L.stack L.action).left
  let qA := (stackActionQuotientForget T (Ln).stack (Ln).action).left
  have i₁' : @Iso ((stackActionQuotient T (Ln).stack (Ln).action).X.toSchPseudofunctor ⟶
      (stackActionQuotient T (Ln).stack (Ln).action).X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (Q.vcomp R) (𝟙 _) := i₁
  obtain ⟨i₂⟩ := stackActionQuotientMap_forget_iso T L.stack (Ln).stack L.action (Ln).action snd
  have i₂' : @Iso ((stackActionQuotient T L.stack L.action).X.toSchPseudofunctor ⟶
      (BT).X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory (R.vcomp qA) qL := i₂
  refine ⟨t₀, j.vcomp Q, hc, representableOpenImmersion_vcomp_of_isFiberwiseEquiv_right j hj Q hR',
    ⟨?_⟩, fun c => ?_⟩
  · have i₃ : @Iso ((stackActionQuotient T (Ln).stack (Ln).action).X.toSchPseudofunctor ⟶
        (BT).X.toSchPseudofunctor) Pseudofunctor.StrongTrans.homCategory (Q.vcomp qL) qA :=
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) Q i₂'.symm ≪≫
        (Bicategory.associator (B := SchPseudofunctor.{0}) Q R qA).symm ≪≫
        Bicategory.whiskerRightIso (B := SchPseudofunctor.{0}) i₁' qA ≪≫
        Bicategory.leftUnitor (B := SchPseudofunctor.{0}) qA
    exact Bicategory.associator (B := SchPseudofunctor.{0}) j Q qL ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{0}) j i₃ ≪≫ i
  · have hinj := (stackPointsMap_bijective_of_isFiberwiseEquiv R hR).1
    refine (hcov (zero ≫ snd) (stackPointsMap R c)).imp ?_ ?_
    · rintro ⟨x, hx⟩
      refine ⟨x, hinj ?_⟩
      rw [← stackPointsMap_vcomp_apply, ← hx]
      exact congrFun (stackPointsMap_eq_of_nonempty_iso
        (nonempty_equivariantQuotientMap_comp_iso zero snd)) x
    · rintro ⟨x, hx⟩
      refine ⟨x, hinj ?_⟩
      rw [stackPointsMap_vcomp_apply, ← stackPointsMap_vcomp_apply Q R, ← hx]
      have h : stackPointsMap (Q.vcomp R) = id :=
        (stackPointsMap_eq_of_nonempty_iso ⟨i₁'⟩).trans (stackPointsMap_id _)
      exact congrFun h _

end HodgeAtoms.Stack
