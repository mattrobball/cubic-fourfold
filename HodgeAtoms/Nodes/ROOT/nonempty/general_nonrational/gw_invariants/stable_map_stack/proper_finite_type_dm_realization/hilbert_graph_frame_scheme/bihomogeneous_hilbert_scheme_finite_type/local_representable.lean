module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.ample_opens
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_scheme_finite_type.local_representable_helpers
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.opens
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_scheme_finite_type.restricted_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_scheme_finite_type.map_comap_of_isIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_scheme_finite_type.projective_over_base
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.graph
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.numerics
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.polynomial
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.universal
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.membership
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.bihomogeneous_hilbert_representable.euler
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic
public import Hironaka.Scheme.ProjectiveBundle.Proper
public import Mathlib.RingTheory.HopkinsLevitzki
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.DivisorFirstDifference
public import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuot.FibreHilbert
import StacksFrontier.AlgebraicGeometry.Quot.ProjectiveQuotClosedSubschemeBaseChange
import StacksFrontier.AlgebraicGeometry.Quot.C1590Private.FibreHilbertLocus
import StacksFrontier.AlgebraicGeometry.Flatness.FlatteningFunctor.WeilRestriction
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.hilbert_condition_base_change
public section
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
open Stacks.AlgebraicGeometry Stacks.AlgebraicGeometry.ProjectiveQuot
open Stacks.AlgebraicGeometry.ProperFlatFibreEulerCharacteristic
open TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms.BihomogeneousHilbert

/-- The restriction of the bihomogeneous Hilbert functor to an open subscheme of the base
over which the given invertible sheaves become ample is representable by a scheme proper
over that open: the representing scheme is the open-restriction locus of the projective
universal flat family for the restricted morphism. -/
theorem bihomogeneousHilbertScheme_local_representable
    {S : Scheme.{u}} (W : Scheme.{u}) (w : W ⟶ S)
    [IsGrothendieckProjective w] [LocallyOfFinitePresentation w]
    (L₁ L₂ : TauCeti.AlgebraicGeometry.InvertibleSheaf W)
    (hA : HodgeAtoms.IsSheafRelativelyAmple w
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L₁ L₂))
    (poly : MvPolynomial (Fin 2) ℚ)
    (V : S.Opens)
    (hopen : Stacks.Ample.IsAmple (w ⁻¹ᵁ V).toScheme
      (((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (w ⁻¹ᵁ V).ι).obj
        (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L₁ L₂)).obj)) :
    ∃ (H' : Over V.toScheme), IsProper H'.hom ∧
      Nonempty ((openRestrictionFunctor V
        (bihomogeneousHilbertSubfunctor W w L₁ L₂ poly).toFunctor).RepresentableBy H') := by
  classical
  haveI hGPsnd : IsGrothendieckProjective (pullback.snd w V.ι) :=
    isGrothendieckProjective_pullback_snd w V.ι
  haveI hGP : IsGrothendieckProjective (morphismRestrict w V) := by
    obtain ⟨E, hqc, hft, i, hi, hcomp⟩ :=
      IsGrothendieckProjective.exists_isClosedImmersion (f := pullback.snd w V.ι)
    refine ⟨E, hqc, hft, (pullbackRestrictIsoRestrict w V).inv ≫ i, inferInstance, ?_⟩
    show ((pullbackRestrictIsoRestrict w V).inv ≫ i) ≫ E.projectiveBundleπ = _
    rw [Category.assoc, hcomp]
    rfl
  haveI hproper : IsProper (morphismRestrict w V) := by
    haveI hsnd : IsProper (pullback.snd w V.ι) := inferInstance
    show IsProper ((pullbackRestrictIsoRestrict w V).inv ≫ pullback.snd w V.ι)
    exact (MorphismProperty.cancel_left_of_respectsIso @IsProper
      (pullbackRestrictIsoRestrict w V).inv (pullback.snd w V.ι)).mpr hsnd
  haveI hlfp : LocallyOfFinitePresentation (morphismRestrict w V) := by
    have hsnd : LocallyOfFinitePresentation (pullback.snd w V.ι) := inferInstance
    show LocallyOfFinitePresentation ((pullbackRestrictIsoRestrict w V).inv ≫ pullback.snd w V.ι)
    exact (MorphismProperty.cancel_left_of_respectsIso @LocallyOfFinitePresentation
      (pullbackRestrictIsoRestrict w V).inv (pullback.snd w V.ι)).mpr hsnd
  set Λ := TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L₁ L₂ with hΛdef
  set Λv := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (w ⁻¹ᵁ V).ι).obj Λ with hΛv
  set L₁v := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (w ⁻¹ᵁ V).ι).obj L₁ with hL₁v
  set L₂v := (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (w ⁻¹ᵁ V).ι).obj L₂ with hL₂v
  -- the closed immersion into a relative projective space over ↑V
  obtain ⟨n, d, hd, i, hi, hcomm, ⟨e₀⟩⟩ :=
    exists_closedImmersion_projectiveSpaceOver_of_isAmple' (V := V.toScheme)
      (morphismRestrict w V) Λv hopen
  -- the universal ideal sheaf over ↑V for the diagonal specialization of `poly`
  set Q : Polynomial ℚ :=
    MvPolynomial.aeval (fun _ : Fin 2 => Polynomial.C (d : ℚ) * Polynomial.X) poly with hQdef
  set E : (projectiveSpaceOver n V.toScheme).IdealSheafData := i.ker with hEdef
  obtain ⟨H, h, U, hproperH, hflatU, hlfpU, hEU, hfamU, huniv⟩ :=
    exists_universal_ideal_le V.toScheme n Q E
  -- Stage 2: the restriction of the bihomogeneous Hilbert functor to schemes over V
  -- is isomorphic to the bihomogeneous Hilbert functor of the restricted morphism
  set F := (bihomogeneousHilbertSubfunctor W w L₁ L₂ poly).toFunctor with hFdef
  set G := (bihomogeneousHilbertSubfunctor (w ⁻¹ᵁ V).toScheme (morphismRestrict w V) L₁v
    L₂v poly).toFunctor with hGdef
  let Θcomp (T : (Over V.toScheme)ᵒᵖ) :
      (openRestrictionFunctor V F).obj T ≃ G.obj T :=
    { toFun := fun x => ⟨x.1.comap (pullbackOpensIso W w V T.unop).hom,
        (hilbertFiberCondition_opens W w L₁ L₂ poly V T.unop _).mpr
          (by rw [map_comap_of_isIso]; exact x.2)⟩
      invFun := fun y => ⟨y.1.map (pullbackOpensIso W w V T.unop).hom,
        (hilbertFiberCondition_opens W w L₁ L₂ poly V T.unop _).mp y.2⟩
      left_inv := fun x => Subtype.ext (map_comap_of_isIso x.1)
      right_inv := fun y => Subtype.ext (comap_map_of_isIso y.1) }
  let Θ : openRestrictionFunctor V F ≅ G := NatIso.ofComponents
    (fun T => Equiv.toIso (Θcomp T))
    (fun {T T'} f => by
      -- the key commutation of the induced maps on the base-changed schemes
      have key : (pullbackOpensIso W w V T'.unop).hom ≫
            ((Over.pullback w).map (restrictHom V f.unop)).left =
          ((Over.pullback (morphismRestrict w V)).map f.unop).left ≫
            (pullbackOpensIso W w V T.unop).hom := by
        set b := ((Over.pullback w).map (restrictHom V f.unop)).left with hb
        set b' := ((Over.pullback (morphismRestrict w V)).map f.unop).left with hb'
        have hb₁ : b ≫ pullback.fst (T.unop.hom ≫ V.ι) w =
            pullback.fst (T'.unop.hom ≫ V.ι) w ≫ f.unop.left := by
          simp [hb, restrictHom_left]
        have hb₂ : b ≫ pullback.snd (T.unop.hom ≫ V.ι) w =
            pullback.snd (T'.unop.hom ≫ V.ι) w := by
          simp [hb]
        have hb₁' : b' ≫ pullback.fst T.unop.hom (morphismRestrict w V) =
            pullback.fst T'.unop.hom (morphismRestrict w V) ≫ f.unop.left := by
          simp [hb']
        have hb₂' : b' ≫ pullback.snd T.unop.hom (morphismRestrict w V) =
            pullback.snd T'.unop.hom (morphismRestrict w V) := by
          simp [hb']
        apply pullback.hom_ext
        · show (pullbackOpensIso W w V T'.unop).hom ≫ b ≫
              pullback.fst (T.unop.hom ≫ V.ι) w =
            b' ≫ (pullbackOpensIso W w V T.unop).hom ≫
              pullback.fst (T.unop.hom ≫ V.ι) w
          rw [hb₁, ← Category.assoc, pullbackOpensIso_hom_fst W w V T'.unop,
            pullbackOpensIso_hom_fst W w V T.unop, hb₁']
        · show (pullbackOpensIso W w V T'.unop).hom ≫ b ≫
              pullback.snd (T.unop.hom ≫ V.ι) w =
            b' ≫ (pullbackOpensIso W w V T.unop).hom ≫
              pullback.snd (T.unop.hom ≫ V.ι) w
          rw [hb₂, pullbackOpensIso_hom_snd W w V T'.unop,
            pullbackOpensIso_hom_snd W w V T.unop, ← Category.assoc, hb₂']
      apply ConcreteCategory.ext_apply
      intro x
      apply Subtype.ext
      show ((x.1.comap ((Over.pullback w).map (restrictHom V f.unop)).left).comap
          (pullbackOpensIso W w V T'.unop).hom) =
        ((x.1.comap (pullbackOpensIso W w V T.unop).hom).comap
          ((Over.pullback (morphismRestrict w V)).map f.unop).left)
      rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp, key])
  -- Stage 2.5: the locus of `H` over which the fibres of the universal family have
  -- bihomogeneous Hilbert polynomial `poly` is open and closed.
  set pH := projectiveSpaceOverMap n h with hpHdef
  set g : U.subscheme ⟶ H := U.subschemeι ≫ (projectiveSpaceOver n H ↘ H) with hgdef
  obtain ⟨θ, hθ⟩ := exists_iso_subscheme_of_ker_eq i E hEdef.symm
  have hθmr : θ.inv ≫ morphismRestrict w V =
      E.subschemeι ≫ (projectiveSpaceOver n V.toScheme ↘ V.toScheme) := by
    rw [← hcomm, ← Category.assoc, ← hθ, ← Category.assoc, Iso.inv_hom_id,
      Category.id_comp]
  have hEcE : (E.comapIso pH).hom ≫ pullback.snd pH E.subschemeι ≫ E.subschemeι =
      (E.comap pH).subschemeι ≫ pH :=
    (isPullback_subschemeι_comap E pH).w.symm
  have hmapid : U.map (𝟙 (projectiveSpaceOver n H)) = U := Scheme.IdealSheafData.map_id U
  have hEUc : E.comap pH ≤ U.map (𝟙 (projectiveSpaceOver n H)) := by
    rw [hmapid]; exact hEU
  set sU := Scheme.IdealSheafData.subschemeMap U (E.comap pH) (𝟙 (projectiveSpaceOver n H))
    hEUc with hsUdef
  set hu : U.subscheme ⟶ (w ⁻¹ᵁ V).toScheme :=
    sU ≫ (E.comapIso pH).hom ≫ pullback.snd pH E.subschemeι ≫ θ.inv with hudef
  have hsuE : sU ≫ (E.comap pH).subschemeι = U.subschemeι := by
    have hsub := Scheme.IdealSheafData.subschemeMap_subschemeι U (E.comap pH)
      (𝟙 (projectiveSpaceOver n H)) hEUc
    rwa [Category.comp_id] at hsub
  have hu_fst : hu ≫ morphismRestrict w V = g ≫ h := by
    have h2 : θ.inv ≫ morphismRestrict w V =
        E.subschemeι ≫ (projectiveSpaceOver n V.toScheme ↘ V.toScheme) := hθmr
    have h3 : (E.comapIso pH).hom ≫ pullback.snd pH E.subschemeι ≫ E.subschemeι =
        (E.comap pH).subschemeι ≫ pH := hEcE
    have h4 : sU ≫ (E.comap pH).subschemeι = U.subschemeι := hsuE
    have hp : pH ≫ (projectiveSpaceOver n V.toScheme ↘ V.toScheme) =
        (projectiveSpaceOver n H ↘ H) ≫ h := by
      rw [hpHdef]
      exact projectiveSpaceOverMap_fst n h
    calc hu ≫ morphismRestrict w V
        = sU ≫ (E.comapIso pH).hom ≫ pullback.snd pH E.subschemeι ≫
            (θ.inv ≫ morphismRestrict w V) := by simp only [hudef, Category.assoc]
      _ = sU ≫ (E.comapIso pH).hom ≫ pullback.snd pH E.subschemeι ≫
            (E.subschemeι ≫ (projectiveSpaceOver n V.toScheme ↘ V.toScheme)) := by rw [h2]
      _ = (sU ≫ (E.comapIso pH).hom ≫ pullback.snd pH E.subschemeι ≫ E.subschemeι) ≫
            (projectiveSpaceOver n V.toScheme ↘ V.toScheme) := by simp only [Category.assoc]
      _ = (sU ≫ ((E.comap pH).subschemeι ≫ pH)) ≫
            (projectiveSpaceOver n V.toScheme ↘ V.toScheme) := by
          simp only [← Category.assoc, h3]
      _ = U.subschemeι ≫ pH ≫
            (projectiveSpaceOver n V.toScheme ↘ V.toScheme) := by
          simp only [← Category.assoc, h4]
      _ = U.subschemeι ≫ ((projectiveSpaceOver n H ↘ H) ≫ h) := by rw [hp]
      _ = g ≫ h := by rw [hgdef, ← Category.assoc]
  -- the twisted sheaves whose fibre Euler characteristics are computed
  set ℳ₁ : InvertibleSheaf U.subscheme :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback hu).obj L₁v with hℳ₁def
  set ℳ₂ : InvertibleSheaf U.subscheme :=
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback hu).obj L₂v with hℳ₂def
  set 𝒢 : ℕ → ℕ → U.subscheme.Modules := fun a b =>
    (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct
      (TauCeti.tensorPow ℳ₁ a) (TauCeti.tensorPow ℳ₂ b)).obj with h𝒢def
  have h𝒢inv : ∀ a b,
      Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible U.subscheme.presheaf
        U.subscheme.ringCatSheaf.property (𝒢 a b) := fun a b =>
    stacksIsInvertibleInvertibleSheafObj _ _
  have hfp_g : FinitePresentation g :=
    ⟨by rw [hgdef]; exact hlfpU, inferInstance, inferInstance⟩
  have h𝒢flat : ∀ a b, IsFlatOver g.toLRSHom.toShHom (𝒢 a b) := fun a b => by
    haveI : Flat g := by rw [hgdef]; exact hflatU
    haveI := h𝒢inv a b
    haveI : Stacks.FiniteLocallyFree.IsFiniteLocallyFree (𝒢 a b) :=
      Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.isFiniteLocallyFree
        (𝒢 a b) 1
    haveI := (Stacks.FiniteLocallyFree.isFiniteLocallyFree_iff_algebraicGeometry
      (𝒢 a b)).2 ‹Stacks.FiniteLocallyFree.IsFiniteLocallyFree (𝒢 a b)›
    exact Stacks.AlgebraicGeometry.VectorBundleCodimensionOne.isFlatOver_of_isFiniteLocallyFree
      g (𝒢 a b)
  have hφ : ∀ a b, IsLocallyConstant (fibreCoherentEulerCharacteristic g (𝒢 a b)) := fun a b =>
    (isLocallyConstant_fibreCoherentEulerCharacteristic_and_baseChange g hfp_g (𝒢 a b)
      (h𝒢flat a b)).1
  have hQdatum : ∀ x, ∃ Q : MvPolynomial (Fin 2) ℚ, Q.totalDegree ≤ n ∧
      ∀ a b : ℕ, MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q =
        ((fibreCoherentEulerCharacteristic g (𝒢 a b) x : ℤ) : ℚ) := by
    intro x
    haveI : IsProper (projectiveSpaceOver n H ↘ H) := isProper_projectiveSpaceOver n H
    haveI : IsProper g := by rw [hgdef]; infer_instance
    haveI hf' : IsProper (g.fiberToSpecResidueField x) :=
      inferInstanceAs (IsProper (pullback.snd g (H.fromSpecResidueField x)))
    have hK : @IsNoetherianRing ↥(H.residueField x)
        Field.toSemifield.toCommSemiring.toSemiring := by
      rw [isNoetherianRing_iff_ideal_fg]
      intro I
      by_cases hI : I = ⊤
      · rw [hI]; exact Ideal.fg_top _
      · have hbot : I = ⊥ := by
          rw [eq_bot_iff]
          intro r hr
          rw [Ideal.mem_bot]
          by_cases h0 : r = 0
          · exact h0
          · exfalso
            have h1 : r⁻¹ * r ∈ I := I.mul_mem_left r⁻¹ hr
            rw [inv_mul_cancel₀ h0] at h1
            exact hI ((Ideal.eq_top_iff_one I).mpr h1)
        rw [hbot]; exact Submodule.fg_bot
    have hK' : @IsNoetherianRing ↥(H.residueField x) CommRing.toCommSemiring.toSemiring := hK
    have hΓ : IsNoetherianRing Γ(Spec (H.residueField x), ⊤) :=
      @isNoetherianRing_of_ringEquiv ↥(H.residueField x)
        CommRing.toCommSemiring.toSemiring _ _
        (Scheme.ΓSpecIso (H.residueField x)).symm.commRingCatIsoToRingEquiv hK'
    haveI hspec : IsLocallyNoetherian (Spec (H.residueField x)) :=
      isLocallyNoetherian_of_affine_cover
        (S := fun _ : Unit ↦ ⟨⊤, isAffineOpen_top (Spec (H.residueField x))⟩)
        (by simp) (fun _ => hΓ)
    haveI : IsLocallyNoetherian (g.fiber x) :=
      LocallyOfFiniteType.isLocallyNoetherian (g.fiberToSpecResidueField x)
    set p' := projectiveSpaceOverMap n (H.fromSpecResidueField x) with hp'def
    set A' := pullback U.subschemeι p' with hA'def
    have hpaste : IsPullback (pullback.fst U.subschemeι p')
        (pullback.snd U.subschemeι p' ≫ pullback.fst (terminal.from
          (Spec (H.residueField x))) (terminal.from (projectiveSpaceAtUniverse.{u} n)))
        g (H.fromSpecResidueField x) :=
      IsPullback.paste_vert (IsPullback.of_hasPullback U.subschemeι p')
        (isPullback_projectiveSpaceOverMap n (H.fromSpecResidueField x))
    set isoF : A' ≅ pullback g (H.fromSpecResidueField x) := hpaste.isoPullback
    have hdimA : topologicalKrullDim A' ≤ (n : WithBot ℕ∞) := by
      have hfCi : IsClosedImmersion (pullback.snd U.subschemeι p') := inferInstance
      have hinc : Topology.IsInducing ⇑(pullback.snd U.subschemeι p') :=
        hfCi.isClosedEmbedding.isInducing
      refine (Topology.IsInducing.topologicalKrullDim_le hinc).trans ?_
      have hP : topologicalKrullDim
          (Stacks.AlgebraicGeometry.projectiveSpaceOverRing n
            (CommRingCat.of ↥(H.residueField x))) = (n : WithBot ℕ∞) :=
        Stacks.AlgebraicGeometry.topologicalKrullDim_projectiveSpaceOverRing _ n
      exact hP.le
    have hdimf : topologicalKrullDim (g.fiber x) ≤ (n : WithBot ℕ∞) := by
      have hdimE : topologicalKrullDim (g.fiber x) = topologicalKrullDim A' :=
        (IsHomeomorph.topologicalKrullDim_eq _
          (Scheme.homeoOfIso isoF).isHomeomorph).symm
      rw [hdimE]
      exact hdimA
    -- the L_j on the fibre, and the twisted Euler polynomial of the fibre
    set N₁ : InvertibleSheaf (g.fiber x) :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (g.fiberι x)).obj ℳ₁ with hN₁def
    set N₂ : InvertibleSheaf (g.fiber x) :=
      (TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (g.fiberι x)).obj ℳ₂ with hN₂def
    haveI hInvFin : ∀ i : Fin 2,
        Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible (g.fiber x).presheaf
          (g.fiber x).ringCatSheaf.property (![N₁.obj, N₂.obj] i) := by
      intro i
      fin_cases i
      · exact stacksIsInvertibleInvertibleSheafObj (g.fiber x) N₁
      · exact stacksIsInvertibleInvertibleSheafObj (g.fiber x) N₂
    have hFun : Stacks.Root.SheafOfModules.IsCoherent
        (SheafOfModules.unit (g.fiber x).ringCatSheaf) :=
      Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_unit
    haveI := hFun
    obtain ⟨Q, hQdeg, hQ⟩ :=
      Stacks.AlgebraicGeometry.exists_eulerPolynomial_twistedSheaf_of_isProper
        (↥(H.residueField x)) (g.fiberToSpecResidueField x) ![N₁.obj, N₂.obj]
        (SheafOfModules.unit (g.fiber x).ringCatSheaf) hFun
    have hsupp : topologicalKrullDim (Stacks.SheafOfModules.supp
        (SheafOfModules.unit (g.fiber x).ringCatSheaf)) ≤ (n : WithBot ℕ∞) :=
      (topologicalKrullDim_subspace_le (g.fiber x) _).trans hdimf
    refine ⟨Q, ?_, fun a b => ?_⟩
    · rcases hQdeg with h0 | h0
      · rw [h0, MvPolynomial.totalDegree_zero]
        exact Nat.zero_le _
      · have h3 : (Q.totalDegree : WithBot ℕ∞) ≤ (n : WithBot ℕ∞) := h0.trans hsupp
        have h4 : (Q.totalDegree : ℕ∞) ≤ (n : ℕ∞) := WithBot.coe_le_coe.mp h3
        exact ENat.natCast_le_natCast.mp h4
    · have h1 := hQ ![((a : ℤ)), ((b : ℤ))]
      have hfun : (fun j => ((![((a : ℤ)), ((b : ℤ))] j : ℚ))) =
          ![(a : ℚ), (b : ℚ)] := by
        funext j
        fin_cases j <;> simp
      rw [hfun] at h1
      rw [h1]
      have e₁ := twistedSheafNatIso (g.fiber x)
        (SheafOfModules.unit (g.fiber x).ringCatSheaf) N₁ N₂ a b
      obtain ⟨e₂⟩ := nonempty_bihomogeneousTwist_unit_iso N₁ N₂ a b
      obtain ⟨e₃⟩ := nonempty_pullback_biPow_iso (g.fiberι x)
        ℳ₁ ℳ₂ N₁ N₂ (Iso.refl _) (Iso.refl _) a b
      haveI hCohF : Stacks.Root.SheafOfModules.IsCoherent
          (twistedSheaf (SheafOfModules.unit (g.fiber x).ringCatSheaf) ![N₁.obj, N₂.obj]
            ![((a : ℤ)), ((b : ℤ))]) :=
        Stacks.AlgebraicGeometry.twistedSheaf_isCoherent _ _ _
      haveI hinvG : Stacks.AlgebraicGeometry.SheafOfModules.IsInvertible
          (g.fiber x).presheaf (g.fiber x).ringCatSheaf.property
          ((Scheme.Modules.pullback (g.fiberι x)).obj (𝒢 a b)) := by
        have h := stacksIsInvertibleInvertibleSheafObj (g.fiber x)
          ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback (g.fiberι x)).obj
            (TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct
              (TauCeti.tensorPow ℳ₁ a) (TauCeti.tensorPow ℳ₂ b)))
        rwa [TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback_obj_obj] at h
      have e : twistedSheaf (SheafOfModules.unit (g.fiber x).ringCatSheaf) ![N₁.obj, N₂.obj]
            ![((a : ℤ)), ((b : ℤ))] ≅
          (Scheme.Modules.pullback (g.fiberι x)).obj (𝒢 a b) :=
        e₁ ≪≫ e₂ ≪≫ e₃.symm
      haveI hCohG : Stacks.Root.SheafOfModules.IsCoherent
          ((Scheme.Modules.pullback (g.fiberι x)).obj (𝒢 a b)) :=
        Stacks.AlgebraicGeometry.SheafOfModules.isCoherent_of_isInvertible
          (↥(H.residueField x)) (g.fiberToSpecResidueField x) _
      exact congrArg (fun z : ℤ => (z : ℚ))
        (Stacks.AlgebraicGeometry.eulerCharacteristic_eq_of_iso
          (↥(H.residueField x)) (g.fiberToSpecResidueField x) e)
  -- Stage 2.5: the locus of `H` over which the fibres of the universal family have
  -- bihomogeneous Hilbert polynomial `poly` is open and closed.
  have hB : IsClopen {x : H | ∀ a b : ℕ,
      MvPolynomial.eval ![(a : ℚ), (b : ℚ)] poly =
        ((fibreCoherentEulerCharacteristic g (𝒢 a b) x : ℤ) : ℚ)} :=
    isClopen_setOf_eval_eq (fun a b x => fibreCoherentEulerCharacteristic g (𝒢 a b) x)
      hφ n hQdatum poly
  set B' : H.Opens := ⟨_, hB.isOpen⟩ with hBdef
  haveI : IsClosedImmersion B'.ι :=
    (Scheme.Opens.isClosedImmersion_ι_iff B').mpr hB.isClosed
  -- Stage 3: the clopen piece B' of the universal family is proper over V and
  -- represents the restriction of the bihomogeneous Hilbert functor to schemes over V.
  have hproper' : IsProper (B'.ι ≫ h) := inferInstance
  refine ⟨Over.mk (B'.ι ≫ h), hproper', ⟨?_⟩⟩
  have eG : G.RepresentableBy (Over.mk (B'.ι ≫ h)) := by
    classical
    let mkElem : ∀ (T : (Over V.toScheme)ᵒᵖ) (l : T.unop ⟶ Over.mk (B'.ι ≫ h)),
        G.obj T := fun T l => by
      have hat : (l.left ≫ B'.ι) ≫ h = T.unop.hom := by
        rw [Category.assoc]
        exact Over.w l
      let γ := projectiveSpaceOverMap n (l.left ≫ B'.ι)
      let fT : projectiveSpaceOver n T.unop.left ⟶ T.unop.left :=
        projectiveSpaceOver n T.unop.left ↘ T.unop.left
      let J' := U.comap γ
      let gE := graphEmbedding (morphismRestrict w V) i hcomm T.unop.hom
      have hgE_map : gE ≫ projectiveSpaceOverMap n T.unop.hom =
          pullback.snd T.unop.hom (morphismRestrict w V) ≫ i :=
        graphEmbedding_map (morphismRestrict w V) i hcomm T.unop.hom
      have hgE_fT : gE ≫ fT = pullback.fst T.unop.hom (morphismRestrict w V) :=
        graphEmbedding_structure (morphismRestrict w V) i hcomm T.unop.hom
      have hgE_closed : IsClosedImmersion gE :=
        isClosedImmersion_graphEmbedding (morphismRestrict w V) i hcomm T.unop.hom
      -- flatness and finite presentation of the restriction to W_T
      have hzU_flat : Flat (J'.subschemeι ≫ fT) := by
        have h1 : IsPullback
            (Scheme.IdealSheafData.subschemeMap J' U γ (U.le_map_comap γ))
            (J'.subschemeι ≫ fT) (U.subschemeι ≫ (projectiveSpaceOver n H ↘ H))
            (l.left ≫ B'.ι) :=
          U.isPullback_subschemeMap_comap (projectiveSpaceOver n H ↘ H)
            (isPullback_projectiveSpaceOverMap n (l.left ≫ B'.ι))
        exact MorphismProperty.of_isPullback h1 hflatU
      have hzU_lfp : LocallyOfFinitePresentation (J'.subschemeι ≫ fT) := by
        have h1 : IsPullback
            (Scheme.IdealSheafData.subschemeMap J' U γ (U.le_map_comap γ))
            (J'.subschemeι ≫ fT) (U.subschemeι ≫ (projectiveSpaceOver n H ↘ H))
            (l.left ≫ B'.ι) :=
          U.isPullback_subschemeMap_comap (projectiveSpaceOver n H ↘ H)
            (isPullback_projectiveSpaceOverMap n (l.left ≫ B'.ι))
        exact MorphismProperty.of_isPullback h1 hlfpU
      -- the map from the flat W_T-family into the universal family is an isomorphism
      have hmB : J' ≤ (J'.comap gE).map gE := Scheme.IdealSheafData.le_map_comap J' gE
      let mB := Scheme.IdealSheafData.subschemeMap (J'.comap gE) J' gE hmB
      have hmB_sub : mB ≫ J'.subschemeι = (J'.comap gE).subschemeι ≫ gE :=
        Scheme.IdealSheafData.subschemeMap_subschemeι (J'.comap gE) J' gE hmB
      have hmB_iso : IsIso mB := by
        have h1 : ((J'.comap gE).subschemeι ≫ gE).ker = J'.subschemeι.ker := by
          rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
            Scheme.IdealSheafData.ker_subschemeι]
          have hmap :=
            AlgebraicGeometry.Scheme.IdealSheafData.map_comap_of_isClosedImmersion
              J' gE
          rw [hmap, sup_eq_left.mpr]
          have hk : gE.ker ≤ J' := by
            rw [show gE = graphEmbedding (morphismRestrict w V) i hcomm T.unop.hom from rfl,
              ker_graphEmbedding (morphismRestrict w V) i hcomm T.unop.hom]
            have ht : T.unop.hom = (l.left ≫ B'.ι) ≫ h := hat.symm
            rw [ht, ← projectiveSpaceOverMap_comp, Scheme.IdealSheafData.comap_comp]
            exact Scheme.IdealSheafData.comap_mono γ (hmapid ▸ hEU)
          exact hk
        exact IsClosedImmersion.isIso_of_ker_eq ((J'.comap gE).subschemeι ≫ gE)
          J'.subschemeι mB hmB_sub h1
      have hq : (J'.comap gE).subschemeι ≫ pullback.fst T.unop.hom (morphismRestrict w V) =
          mB ≫ (J'.subschemeι ≫ fT) := by
        rw [← Category.assoc, hmB_sub, Category.assoc, hgE_fT]
      haveI := hmB_iso
      refine ⟨(J'.comap gE), ?_, ?_, ?_⟩
      · rw [hq]
        exact (MorphismProperty.cancel_left_of_respectsIso @Flat mB _).mpr hzU_flat
      · rw [hq]
        exact (MorphismProperty.cancel_left_of_respectsIso
          @LocallyOfFinitePresentation mB _).mpr hzU_lfp
      · -- Fibre clause: for every geometric point, the fibre has Hilbert polynomial `poly`.
        intro K hK hAK s
        -- the let-bound objects of the goal, exposed as local definitions
        let σ := s ≫ T.unop.hom
        let WK := pullback (w ∣_ V) σ
        let I := J'.comap gE
        let z := I.subschemeι ≫ pullback.fst T.unop.hom (w ∣_ V)
        let Z := pullback z s
        let e : Z ⟶ WK := pullback.lift
          (pullback.fst z s ≫ I.subschemeι ≫ pullback.snd T.unop.hom (w ∣_ V))
          (pullback.snd z s)
          (by
            rw [Category.assoc, Category.assoc, ← pullback.condition]
            change pullback.fst z s ≫ z ≫ T.unop.hom = _
            rw [pullback.condition_assoc])
        have hzLet : z = I.subschemeι ≫ pullback.fst T.unop.hom (w ∣_ V) := rfl
        have hZLet : Z = pullback z s := rfl
        haveI hGPσ : IsGrothendieckProjective (pullback.snd (w ∣_ V) σ) :=
          isGrothendieckProjective_pullback_snd (w ∣_ V) σ
        haveI hProperσ : IsProper (pullback.snd (w ∣_ V) σ) := inferInstance
        -- `e` is a closed immersion: factor it through a base change of `jI`, then an iso
        let jI := I.subschemeι
        let Φ' : WK ⟶ pullback T.unop.hom (w ∣_ V) := pullback.lift
          (pullback.snd (w ∣_ V) σ ≫ s) (pullback.fst (w ∣_ V) σ) (by
            rw [Category.assoc, show s ≫ T.unop.hom = σ from rfl, pullback.condition])
        have hΦ'fst : Φ' ≫ pullback.fst T.unop.hom (w ∣_ V) =
            pullback.snd (w ∣_ V) σ ≫ s := pullback.lift_fst _ _ _
        have hΦ'snd : Φ' ≫ pullback.snd T.unop.hom (w ∣_ V) =
            pullback.fst (w ∣_ V) σ := pullback.lift_snd _ _ _
        let dst := pullback jI Φ'
        let p₂' := pullback.snd jI Φ'
        haveI hCI₂ : IsClosedImmersion p₂' := inferInstance
        have heFst : e ≫ pullback.fst (w ∣_ V) σ =
            pullback.fst z s ≫ I.subschemeι ≫ pullback.snd T.unop.hom (w ∣_ V) :=
          pullback.lift_fst _ _ _
        have heSnd : e ≫ pullback.snd (w ∣_ V) σ = pullback.snd z s := pullback.lift_snd _ _ _
        have hjIfst : jI ≫ pullback.fst T.unop.hom (w ∣_ V) = z := rfl
        have hjIsnd : jI ≫ pullback.snd T.unop.hom (w ∣_ V) =
            I.subschemeι ≫ pullback.snd T.unop.hom (w ∣_ V) := rfl
        have hΨ : pullback.fst z s ≫ jI = e ≫ Φ' := by
          apply pullback.hom_ext
          · show pullback.fst z s ≫ (jI ≫ pullback.fst T.unop.hom (w ∣_ V)) =
              e ≫ (Φ' ≫ pullback.fst T.unop.hom (w ∣_ V))
            rw [hjIfst, pullback.condition, hΦ'fst, ← Category.assoc, heSnd]
          · show pullback.fst z s ≫ (jI ≫ pullback.snd T.unop.hom (w ∣_ V)) =
              e ≫ (Φ' ≫ pullback.snd T.unop.hom (w ∣_ V))
            rw [hjIsnd, hΦ'snd, heFst]
        let Ψ' : Z ⟶ dst := pullback.lift (pullback.fst z s) e hΨ
        have hΨ'fst : Ψ' ≫ pullback.fst jI Φ' = pullback.fst z s := pullback.lift_fst _ _ _
        have hΨ'snd : Ψ' ≫ pullback.snd jI Φ' = e := pullback.lift_snd _ _ _
        have h₁ : pullback.fst jI Φ' ≫ z =
            (pullback.snd jI Φ' ≫ pullback.snd (w ∣_ V) σ) ≫ s := by
          have hcond : pullback.fst jI Φ' ≫ I.subschemeι = pullback.snd jI Φ' ≫ Φ' :=
            pullback.condition
          show pullback.fst jI Φ' ≫ I.subschemeι ≫ pullback.fst T.unop.hom (w ∣_ V) =
            (pullback.snd jI Φ' ≫ pullback.snd (w ∣_ V) σ) ≫ s
          rw [← Category.assoc, hcond, Category.assoc, hΦ'fst, Category.assoc]
        let Ψ'' : dst ⟶ Z := pullback.lift (pullback.fst jI Φ')
          (pullback.snd jI Φ' ≫ pullback.snd (w ∣_ V) σ) h₁
        have hΨ''fst : Ψ'' ≫ pullback.fst z s = pullback.fst jI Φ' := pullback.lift_fst _ _ _
        have hΨ''snd : Ψ'' ≫ pullback.snd z s =
            pullback.snd jI Φ' ≫ pullback.snd (w ∣_ V) σ := pullback.lift_snd _ _ _
        have hψcomp1 : Ψ' ≫ Ψ'' = 𝟙 Z := by
          apply pullback.hom_ext
          · rw [Category.assoc, hΨ''fst, hΨ'fst, Category.id_comp]
          · rw [Category.assoc, hΨ''snd, ← Category.assoc, hΨ'snd, heSnd,
              Category.id_comp]
        have hψcomp2 : Ψ'' ≫ Ψ' = 𝟙 dst := by
          apply pullback.hom_ext
          · rw [Category.assoc, hΨ'fst, hΨ''fst, Category.id_comp]
          · rw [Category.assoc, hΨ'snd]
            have hΨ''e : Ψ'' ≫ e = pullback.snd jI Φ' := by
              apply pullback.hom_ext
              · show (Ψ'' ≫ e) ≫ pullback.fst (w ∣_ V) σ =
                  pullback.snd jI Φ' ≫ pullback.fst (w ∣_ V) σ
                rw [Category.assoc, heFst, ← Category.assoc, hΨ''fst]
                have hu2 : pullback.snd jI Φ' ≫ pullback.fst (w ∣_ V) σ =
                    pullback.fst jI Φ' ≫ I.subschemeι ≫ pullback.snd T.unop.hom (w ∣_ V) := by
                  rw [← hΦ'snd, ← Category.assoc, ← pullback.condition, Category.assoc]
                rw [hu2]
              · show (Ψ'' ≫ e) ≫ pullback.snd (w ∣_ V) σ =
                  pullback.snd jI Φ' ≫ pullback.snd (w ∣_ V) σ
                rw [Category.assoc, heSnd, hΨ''snd]
            rw [hΨ''e, Category.id_comp]
        haveI hIsoΨ : IsIso Ψ' := ⟨Ψ'', hψcomp1, hψcomp2⟩
        have he_eq : e = Ψ' ≫ p₂' := (pullback.lift_snd _ _ _).symm
        haveI hCI : IsClosedImmersion e := by rw [he_eq]; infer_instance
        haveI := hmB_iso
        let z' := J'.subschemeι ≫ fT
        let sm := Scheme.IdealSheafData.subschemeMap J' U γ (U.le_map_comap γ)
        let sB := l.left ≫ B'.ι
        let tp := s ≫ sB
        let g' := pullback.fst z s ≫ mB ≫ sm
        have hz'eq : z' = J'.subschemeι ≫ fT := rfl
        have hg'def : g' = pullback.fst z s ≫ mB ≫ sm := rfl
        have hsBeq : sB = l.left ≫ B'.ι := rfl
        have htpeq : tp = s ≫ (l.left ≫ B'.ι) := rfl
        have hz : z = mB ≫ z' := by
          show I.subschemeι ≫ pullback.fst T.unop.hom (w ∣_ V) = mB ≫ (J'.subschemeι ≫ fT)
          rw [← hgE_fT, ← Category.assoc, ← hmB_sub, Category.assoc]
        -- first the equation linking the map to the universal family
        have hγpH : γ ≫ pH = projectiveSpaceOverMap n T.unop.hom := by
          show projectiveSpaceOverMap n (l.left ≫ B'.ι) ≫ projectiveSpaceOverMap n h =
            projectiveSpaceOverMap n T.unop.hom
          rw [projectiveSpaceOverMap_comp, hat]
        have hsm_sub : sm ≫ U.subschemeι = J'.subschemeι ≫ γ :=
          Scheme.IdealSheafData.subschemeMap_subschemeι J' U γ (U.le_map_comap γ)
        have hclaim1 : sm ≫ sU ≫ (E.comapIso pH).hom ≫ pullback.snd pH E.subschemeι ≫
            E.subschemeι = J'.subschemeι ≫ projectiveSpaceOverMap n T.unop.hom := by
          have h1 : sU ≫ (E.comapIso pH).hom ≫ pullback.snd pH E.subschemeι ≫ E.subschemeι =
              U.subschemeι ≫ pH := by
            show sU ≫ ((E.comapIso pH).hom ≫ pullback.snd pH E.subschemeι ≫ E.subschemeι) = _
            rw [hEcE, ← Category.assoc, hsuE]
          rw [h1, ← Category.assoc, hsm_sub, Category.assoc, hγpH]
        have hR' : ((I.subschemeι ≫ pullback.snd T.unop.hom (w ∣_ V)) ≫ θ.hom) ≫ E.subschemeι =
            (mB ≫ (sm ≫ sU ≫ (E.comapIso pH).hom ≫ pullback.snd pH E.subschemeι)) ≫
              E.subschemeι := by
          calc ((I.subschemeι ≫ pullback.snd T.unop.hom (w ∣_ V)) ≫ θ.hom) ≫ E.subschemeι
              = I.subschemeι ≫
                  (pullback.snd T.unop.hom (w ∣_ V) ≫ (θ.hom ≫ E.subschemeι)) := by
                simp only [Category.assoc]
            _ = I.subschemeι ≫ (pullback.snd T.unop.hom (w ∣_ V) ≫ i) := by rw [hθ]
            _ = I.subschemeι ≫ (gE ≫ projectiveSpaceOverMap n T.unop.hom) := by
                rw [← hgE_map]
            _ = (I.subschemeι ≫ gE) ≫ projectiveSpaceOverMap n T.unop.hom := by
                rw [← Category.assoc]
            _ = (mB ≫ J'.subschemeι) ≫ projectiveSpaceOverMap n T.unop.hom := by
                rw [← hmB_sub]
            _ = mB ≫ (J'.subschemeι ≫ projectiveSpaceOverMap n T.unop.hom) := by
                rw [Category.assoc]
            _ = mB ≫ (sm ≫ sU ≫ (E.comapIso pH).hom ≫ pullback.snd pH E.subschemeι ≫
                  E.subschemeι) := by
                rw [← hclaim1]
            _ = (mB ≫ (sm ≫ sU ≫ (E.comapIso pH).hom ≫ pullback.snd pH E.subschemeι)) ≫
                  E.subschemeι := by
                simp only [Category.assoc]
        have hR := (cancel_mono E.subschemeι).mp hR'
        have hfinal : mB ≫ sm ≫ hu =
            (mB ≫ (sm ≫ sU ≫ (E.comapIso pH).hom ≫ pullback.snd pH E.subschemeι)) ≫ θ.inv := by
          rw [hudef]
          simp only [Category.assoc]
        have hgoalA : mB ≫ sm ≫ hu = I.subschemeι ≫ pullback.snd T.unop.hom (w ∣_ V) := by
          rw [hfinal, ← hR, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        -- the cartesian square exhibiting Z as the pullback of the universal family along tp
        have h1sq : IsPullback sm z' g sB := by
          have h := U.isPullback_subschemeMap_comap (projectiveSpaceOver n H ↘ H)
            (isPullback_projectiveSpaceOverMap n (l.left ≫ B'.ι))
          rwa [← hgdef] at h
        have hpaste : IsPullback (pullback.fst z' s ≫ sm) (pullback.snd z' s) g tp :=
          IsPullback.paste_horiz (IsPullback.of_hasPullback z' s) h1sq
        have hPfst : hpaste.isoPullback.hom ≫ pullback.fst g tp =
            pullback.fst z' s ≫ sm := hpaste.isoPullback_hom_fst
        have hPsnd : hpaste.isoPullback.hom ≫ pullback.snd g tp =
            pullback.snd z' s := hpaste.isoPullback_hom_snd
        have hmapEq₁ : z ≫ 𝟙 T.unop.left = mB ≫ z' := by rw [Category.comp_id]; exact hz
        have hmapEq₂ : s ≫ 𝟙 T.unop.left = 𝟙 (Spec (.of K)) ≫ s := by
          rw [Category.comp_id, Category.id_comp]
        have hw₁ : (asIso (pullback.map z s z' s mB (𝟙 (Spec (.of K))) (𝟙 T.unop.left)
            hmapEq₁ hmapEq₂) ≪≫ hpaste.isoPullback).hom ≫ pullback.fst g tp = g' := by
          rw [Iso.trans_hom, asIso_hom, Category.assoc, hPfst, ← Category.assoc,
            Stacks.CategoryTheory.Limits.pullback.map_fst, Category.assoc]
        have hw₂ : (asIso (pullback.map z s z' s mB (𝟙 (Spec (.of K))) (𝟙 T.unop.left)
            hmapEq₁ hmapEq₂) ≪≫ hpaste.isoPullback).hom ≫ pullback.snd g tp =
              pullback.snd z s := by
          rw [Iso.trans_hom, asIso_hom, Category.assoc, hPsnd, Stacks.CategoryTheory.Limits.pullback.map_snd,
            Category.comp_id]
        have hcommΓ : g' ≫ g = pullback.snd z s ≫ tp := by
          have hsq : sm ≫ g = z' ≫ sB := h1sq.w
          show g' ≫ g = pullback.snd z s ≫ (s ≫ sB)
          rw [show g' = pullback.fst z s ≫ mB ≫ sm from rfl]
          calc (pullback.fst z s ≫ mB ≫ sm) ≫ g
              = pullback.fst z s ≫ (mB ≫ (sm ≫ g)) := by simp only [Category.assoc]
            _ = pullback.fst z s ≫ (mB ≫ (z' ≫ sB)) := by rw [hsq]
            _ = (pullback.fst z s ≫ (mB ≫ z')) ≫ sB := by simp only [Category.assoc]
            _ = (pullback.fst z s ≫ z) ≫ sB := by rw [← hz]
            _ = (pullback.snd z s ≫ s) ≫ sB := by rw [pullback.condition]
            _ = pullback.snd z s ≫ (s ≫ sB) := by simp only [Category.assoc]
        have hpull : IsPullback g' (e ≫ pullback.snd (w ∣_ V) σ) g tp := by
          rw [heSnd]
          exact IsPullback.of_iso_pullback ⟨hcommΓ⟩
            (asIso (pullback.map z s z' s mB (𝟙 (Spec (.of K))) (𝟙 T.unop.left)
              hmapEq₁ hmapEq₂) ≪≫ hpaste.isoPullback) hw₁ hw₂
        -- the structure map of WK over Spec K, and the point under the K-point
        letI : WK.Over (Spec (.of K)) := OverClass.ofHom (pullback.snd (w ∣_ V) σ)
        haveI : IsGrothendieckProjective (WK ↘ Spec (.of K)) := hGPσ
        haveI : IsProper (WK ↘ Spec (.of K)) := hProperσ
        have hqX : e ≫ pullback.fst (w ∣_ V) σ = g' ≫ hu := by
          rw [heFst]
          show pullback.fst z s ≫ I.subschemeι ≫ pullback.snd T.unop.hom (w ∣_ V) =
            (pullback.fst z s ≫ mB ≫ sm) ≫ hu
          rw [← hgoalA]
          simp only [Category.assoc]
        have hy : tp default ∈ B'.carrier := by
          have hpt : tp default = B'.ι (l.left (s default)) := by
            show (s ≫ (l.left ≫ B'.ι)) default = _
            simp only [Scheme.Hom.comp_apply]
          rw [hpt]
          have hmem : B'.ι (l.left (s default)) ∈ Set.range ⇑B'.ι :=
            ⟨l.left (s default), rfl⟩
          rwa [Scheme.Opens.range_ι] at hmem
        -- dimension bound: WK is closed in projective space over K
        let γ₀ := projectiveSpaceOverMap n σ
        let Y := pullback i γ₀
        have hY := IsPullback.paste_vert (IsPullback.of_hasPullback i γ₀)
          (isPullback_projectiveSpaceOverMap n σ)
        rw [show pullback.fst (terminal.from ↑V) (terminal.from
          (projectiveSpaceAtUniverse.{u} n)) = projectiveSpaceOver n ↑V ↘ ↑V from rfl,
          hcomm] at hY
        have hdimY : topologicalKrullDim Y ≤ (n : WithBot ℕ∞) := by
          have hfCi : IsClosedImmersion (pullback.snd i γ₀) := inferInstance
          have hle : topologicalKrullDim Y ≤
              topologicalKrullDim (projectiveSpaceOver n (Spec (.of K))) :=
            hfCi.isClosedEmbedding.isInducing.topologicalKrullDim_le
          exact hle.trans (topologicalKrullDim_projectiveSpaceOverRing K n).le
        have hdimWK : topologicalKrullDim WK ≤ (n : WithBot ℕ∞) := by
          have heq : topologicalKrullDim Y = topologicalKrullDim WK :=
            IsHomeomorph.topologicalKrullDim_eq (Scheme.homeoOfIso hY.isoPullback)
              (Scheme.homeoOfIso hY.isoPullback).isHomeomorph
          rw [← heq]
          exact hdimY
        -- fibre polynomial is the universal one, and B' was cut out by it
        obtain ⟨Q, hQdeg, hvalues, hiff⟩ := exists_fibrePolynomial g hu L₁v L₂v K tp
          e (pullback.fst (w ∣_ V) σ) g' hpull hqX n hdimWK default
        have hvals : ∀ a b : ℕ, MvPolynomial.eval ![(a : ℚ), (b : ℚ)] Q =
            ((fibreCoherentEulerCharacteristic g (𝒢 a b) (tp default) : ℤ) : ℚ) := by
          intro a b
          exact hvalues a b
        have hptmem : ∀ a b : ℕ, MvPolynomial.eval ![(a : ℚ), (b : ℚ)] poly =
            ((fibreCoherentEulerCharacteristic g (𝒢 a b) (tp default) : ℤ) : ℚ) := hy
        have hQp : Q = poly :=
          mvPolynomial_eq_of_nat Q poly fun a b => by rw [hvals a b, hptmem a b]
        refine ⟨hGPσ, ?_⟩
        exact (hiff poly).mpr hQp
    have mkElem_ideal : ∀ (T : (Over V.toScheme)ᵒᵖ)
        (l : T.unop ⟶ Over.mk (B'.ι ≫ h)),
        (mkElem T l).1 =
          (U.comap (projectiveSpaceOverMap n (l.left ≫ B'.ι))).comap
            (graphEmbedding (morphismRestrict w V) i hcomm T.unop.hom) := by
      intro T l
      rfl
    let eΛ : Λv ≅ TauCeti.AlgebraicGeometry.InvertibleSheaf.tensorProduct L₁v L₂v :=
      TauCeti.AlgebraicGeometry.InvertibleSheaf.pullbackTensorProductIso (w ⁻¹ᵁ V).ι L₁ L₂
    have hilbert_of_map_to_H : ∀ (Y : Scheme.{u}) (t : Y ⟶ V.toScheme) (a : Y ⟶ H),
        a ≫ h = t →
        let J := U.comap (projectiveSpaceOverMap n a)
        Flat (J.subschemeι ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n Y ↘ Y)) ∧
        LocallyOfFinitePresentation
          (J.subschemeι ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n Y ↘ Y)) ∧
        ProjectiveQuot.familyOfClosedImmersion J.subschemeι ∈
          ProjectiveQuot.hilbertFamilies n 1 Q Y := by
      intro Y t a ha
      dsimp only
      set J := U.comap (projectiveSpaceOverMap n a)
      have hpb := U.isPullback_subschemeMap_comap
        (Stacks.AlgebraicGeometry.projectiveSpaceOver n H ↘ H)
        (Stacks.AlgebraicGeometry.isPullback_projectiveSpaceOverMap n a)
      have hJ_flat : Flat (J.subschemeι ≫
          (Stacks.AlgebraicGeometry.projectiveSpaceOver n Y ↘ Y)) :=
        MorphismProperty.of_isPullback hpb hflatU
      have hJ_lfp : LocallyOfFinitePresentation (J.subschemeι ≫
          (Stacks.AlgebraicGeometry.projectiveSpaceOver n Y ↘ Y)) :=
        MorphismProperty.of_isPullback hpb hlfpU
      have hEq : ProjectiveQuot.familyOfClosedImmersion J.subschemeι =
          ProjectiveQuot.baseChange a
            (ProjectiveQuot.familyOfClosedImmersion U.subschemeι) :=
        (baseChange_familyOfClosedImmersion_idealSheaf a U).symm
      have hJ_mem : ProjectiveQuot.familyOfClosedImmersion J.subschemeι ∈
          ProjectiveQuot.hilbertFamilies n 1 Q Y := by
        rw [hEq]
        exact ProjectiveQuot.baseChange_mem_hilbertFamilies a hfamU
      exact ⟨hJ_flat, hJ_lfp, hJ_mem⟩
    have mkJ_props : ∀ (T : (Over V.toScheme)ᵒᵖ) (I : G.obj T),
        let gE := graphEmbedding (morphismRestrict w V) i hcomm T.unop.hom
        let J := I.1.map gE
        Flat (J.subschemeι ≫
          (Stacks.AlgebraicGeometry.projectiveSpaceOver n T.unop.left ↘ T.unop.left)) ∧
        LocallyOfFinitePresentation (J.subschemeι ≫
          (Stacks.AlgebraicGeometry.projectiveSpaceOver n T.unop.left ↘ T.unop.left)) ∧
        ProjectiveQuot.familyOfClosedImmersion J.subschemeι ∈
          ProjectiveQuot.hilbertFamilies n 1 Q T.unop.left := by
      intro T I
      dsimp only
      set wv := morphismRestrict w V
      set X := T.unop
      set gE := graphEmbedding wv i hcomm X.hom
      set J := I.1.map gE
      have hgE_closed : IsClosedImmersion gE :=
        isClosedImmersion_graphEmbedding wv i hcomm X.hom
      let mB := Scheme.IdealSheafData.subschemeMap I.1 J gE le_rfl
      have hmB_sub : mB ≫ J.subschemeι = I.1.subschemeι ≫ gE :=
        Scheme.IdealSheafData.subschemeMap_subschemeι I.1 J gE le_rfl
      have hmB_ker : (I.1.subschemeι ≫ gE).ker = J.subschemeι.ker := by
        rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
          Scheme.IdealSheafData.ker_subschemeι]
      have hmB_iso : IsIso mB :=
        IsClosedImmersion.isIso_of_ker_eq (I.1.subschemeι ≫ gE) J.subschemeι
          mB hmB_sub hmB_ker
      have hq : I.1.subschemeι ≫ pullback.fst X.hom wv =
          mB ≫ (J.subschemeι ≫
            (Stacks.AlgebraicGeometry.projectiveSpaceOver n X.left ↘ X.left)) := by
        calc I.1.subschemeι ≫ pullback.fst X.hom wv
            = I.1.subschemeι ≫
                (gE ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n X.left ↘ X.left)) := by
                rw [← graphEmbedding_structure wv i hcomm X.hom]
          _ = (I.1.subschemeι ≫ gE) ≫
                (Stacks.AlgebraicGeometry.projectiveSpaceOver n X.left ↘ X.left) := by
                simp only [Category.assoc]
          _ = (mB ≫ J.subschemeι) ≫
                (Stacks.AlgebraicGeometry.projectiveSpaceOver n X.left ↘ X.left) := by
                rw [hmB_sub]
          _ = mB ≫ (J.subschemeι ≫
                (Stacks.AlgebraicGeometry.projectiveSpaceOver n X.left ↘ X.left)) := by
                simp only [Category.assoc]
      have hI_flat := I.2.1
      have hI_lfp := I.2.2.1
      have hJ_flat : Flat (J.subschemeι ≫
          (Stacks.AlgebraicGeometry.projectiveSpaceOver n X.left ↘ X.left)) := by
        have h1 : Flat (I.1.subschemeι ≫ pullback.fst X.hom wv) := hI_flat
        rw [hq] at h1
        exact (MorphismProperty.cancel_left_of_respectsIso @Flat mB _).mp h1
      have hJ_lfp : LocallyOfFinitePresentation (J.subschemeι ≫
          (Stacks.AlgebraicGeometry.projectiveSpaceOver n X.left ↘ X.left)) := by
        have h1 : LocallyOfFinitePresentation (I.1.subschemeι ≫ pullback.fst X.hom wv) :=
          hI_lfp
        rw [hq] at h1
        exact (MorphismProperty.cancel_left_of_respectsIso
          @LocallyOfFinitePresentation mB _).mp h1
      haveI hJf : Flat (J.subschemeι ≫
          (Stacks.AlgebraicGeometry.projectiveSpaceOver n X.left ↘ X.left)) := hJ_flat
      haveI hJl : LocallyOfFinitePresentation (J.subschemeι ≫
          (Stacks.AlgebraicGeometry.projectiveSpaceOver n X.left ↘ X.left)) := hJ_lfp
      have hJ_fam : ProjectiveQuot.familyOfClosedImmersion J.subschemeι ∈
          ProjectiveQuot.families n 1 X.left := familyOfClosedImmersion_mem' J
      have hJ_hilb : ProjectiveQuot.HasFibreHilbertPolynomial Q
          (ProjectiveQuot.quotient (ProjectiveQuot.familyOfClosedImmersion J.subschemeι)) := by
        haveI hfpF : (ProjectiveQuot.quotient
            (ProjectiveQuot.familyOfClosedImmersion J.subschemeι)).IsFinitePresentation :=
          hJ_fam.1
        rw [ProjectiveQuot.hasFibreHilbertPolynomial_iff]
        intro x deg
        let s : Spec (.of (AlgebraicClosure ↥(X.left.residueField x))) ⟶ X.left :=
          Spec.map (CommRingCat.ofHom
            (algebraMap ↥(X.left.residueField x) (AlgebraicClosure ↥(X.left.residueField x)))) ≫
            X.left.fromSpecResidueField x
        have hpt : s default = x := by
          change X.left.fromSpecResidueField x
            (Spec.map (CommRingCat.ofHom
              (algebraMap ↥(X.left.residueField x)
                (AlgebraicClosure ↥(X.left.residueField x)))) default) = x
          exact Scheme.fromSpecResidueField_apply x _
        let σ : Spec (.of (AlgebraicClosure ↥(X.left.residueField x))) ⟶ V.toScheme := s ≫ X.hom
        let wv := morphismRestrict w V
        let p : pullback wv σ ⟶ pullback X.hom wv :=
          pullback.lift (pullback.snd wv σ ≫ s) (pullback.fst wv σ) (by
            simp only [Category.assoc]
            exact pullback.condition.symm)
        have hp_fst : p ≫ pullback.fst X.hom wv = pullback.snd wv σ ≫ s :=
          pullback.lift_fst _ _ _
        have hp_snd : p ≫ pullback.snd X.hom wv = pullback.fst wv σ :=
          pullback.lift_snd _ _ _
        let z : I.1.subscheme ⟶ X.left :=
          I.1.subschemeι ≫ pullback.fst X.hom wv
        let ZK := pullback z s
        let eK : ZK ⟶ pullback wv σ := pullback.lift
          (pullback.fst z s ≫ I.1.subschemeι ≫ pullback.snd X.hom wv)
          (pullback.snd z s) (by
            rw [Category.assoc, Category.assoc, ← pullback.condition]
            change pullback.fst z s ≫ z ≫ X.hom = _
            rw [pullback.condition_assoc])
        have heK_fst : eK ≫ pullback.fst wv σ =
            pullback.fst z s ≫ I.1.subschemeι ≫ pullback.snd X.hom wv :=
          pullback.lift_fst _ _ _
        have heK_snd : eK ≫ pullback.snd wv σ = pullback.snd z s :=
          pullback.lift_snd _ _ _
        have hB := isPullback_fibre_subscheme wv X.hom s I.1 p hp_fst hp_snd
          eK heK_fst heK_snd
        haveI hEclosed : IsClosedImmersion eK :=
          MorphismProperty.of_isPullback hB.flip
            (inferInstance : IsClosedImmersion I.1.subschemeι)
        let ιK : pullback wv σ ⟶
            Stacks.AlgebraicGeometry.projectiveSpaceOver n (Spec (.of (AlgebraicClosure ↥(X.left.residueField x)))) :=
          (pullbackSymmetry wv σ).hom ≫ graphEmbedding wv i hcomm σ
        have hker := ker_fibre_baseChange_graphEmbedding wv i hcomm X.hom s
          I.1 p hp_fst hp_snd eK heK_fst heK_snd
        have hcond := I.2.2.2 (AlgebraicClosure ↥(X.left.residueField x)) s
        dsimp only at hcond
        obtain ⟨hGPK, hBihom⟩ := hcond
        obtain ⟨hO⟩ := nonempty_pullback_biPow_twistingSheaf_iso
          wv i hcomm Λv L₁v L₂v eΛ d e₀ σ
        letI : (pullback wv σ).Over (Spec (.of (AlgebraicClosure ↥(X.left.residueField x)))) :=
          OverClass.ofHom (pullback.snd wv σ)
        haveI hGPK2 : IsGrothendieckProjective
            ((pullback wv σ) ↘ Spec (.of (AlgebraicClosure ↥(X.left.residueField x)))) :=
          isGrothendieckProjective_pullback_snd wv σ
        haveI hProperK : IsProper (pullback.snd wv σ) := inferInstance
        haveI hProperK2 : IsProper ((pullback wv σ) ↘ Spec (.of (AlgebraicClosure ↥(X.left.residueField x)))) := hProperK
        have hιK_struct : ιK ≫
            (Stacks.AlgebraicGeometry.projectiveSpaceOver n (Spec (.of (AlgebraicClosure ↥(X.left.residueField x)))) ↘
              Spec (.of (AlgebraicClosure ↥(X.left.residueField x)))) =
            (pullback wv σ) ↘ Spec (.of (AlgebraicClosure ↥(X.left.residueField x))) := by
          show ιK ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n
            (Spec (.of (AlgebraicClosure ↥(X.left.residueField x)))) ↘ Spec (.of (AlgebraicClosure ↥(X.left.residueField x)))) = pullback.snd wv σ
          dsimp [ιK]
          rw [Category.assoc, graphEmbedding_structure,
            pullbackSymmetry_hom_comp_fst]
        have hιK_closed : IsClosedImmersion ιK := by
          dsimp [ιK]
          haveI : IsClosedImmersion (graphEmbedding wv i hcomm σ) :=
            isClosedImmersion_graphEmbedding wv i hcomm σ
          exact IsClosedImmersion.comp (pullbackSymmetry wv σ).hom
            (graphEmbedding wv i hcomm σ)
        have hP_eK : ProjectiveQuot.HasFibreHilbertPolynomial Q
            ((Scheme.Modules.pushforward (eK ≫ ιK)).obj
              (Stacks.Ample.unitModule ZK)) := by
          have h := hasFibreHilbertPolynomial_pushforward_unit (K := AlgebraicClosure ↥(X.left.residueField x)) (ZK := ZK)
            (X := pullback wv σ) (n := n) eK ιK hιK_struct
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
              (pullback.fst wv σ)).obj L₁v)
            ((TauCeti.AlgebraicGeometry.InvertibleSheaf.pullback
              (pullback.fst wv σ)).obj L₂v)
            d hO poly hBihom
          exact h
        haveI : IsLocallyNoetherian
            (Stacks.AlgebraicGeometry.projectiveSpaceOver n (Spec (.of (AlgebraicClosure ↥(X.left.residueField x))))) :=
          LocallyOfFiniteType.isLocallyNoetherian
            (Stacks.AlgebraicGeometry.projectiveSpaceOver n (Spec (.of (AlgebraicClosure ↥(X.left.residueField x)))) ↘
              Spec (.of (AlgebraicClosure ↥(X.left.residueField x))))
        haveI : IsClosedImmersion (eK ≫ ιK) :=
          IsClosedImmersion.comp eK ιK
        haveI : IsLocallyNoetherian ZK :=
          LocallyOfFiniteType.isLocallyNoetherian (eK ≫ ιK)
        have hcohUnit : Stacks.Root.SheafOfModules.IsCoherent
            (SheafOfModules.unit ZK.ringCatSheaf) :=
          Stacks.AlgebraicGeometry.CoherentTFAE.isCoherent_unit ZK
        have hcohPush : Stacks.Root.SheafOfModules.IsCoherent
            ((Scheme.Modules.pushforward (eK ≫ ιK)).obj
              (SheafOfModules.unit ZK.ringCatSheaf)) :=
          Stacks.AlgebraicGeometry.isCoherent_pushforward_of_isClosedImmersion
            (eK ≫ ιK) _
        have hfp_eK : ((Scheme.Modules.pushforward (eK ≫ ιK)).obj
            (Stacks.Ample.unitModule ZK)).IsFinitePresentation :=
          Stacks.isFinitePresentation_of_isCoherent _
        let Jbase : (Stacks.AlgebraicGeometry.projectiveSpaceOver n (Spec (.of (AlgebraicClosure ↥(X.left.residueField x))))).IdealSheafData :=
          J.comap (Stacks.AlgebraicGeometry.projectiveSpaceOverMap n s)
        have hker' : (eK ≫ ιK).ker = Jbase := by
          simpa only [Jbase, J, gE, ιK, σ, wv] using hker
        obtain ⟨θB, hθB⟩ := exists_iso_subscheme_of_ker_eq (eK ≫ ιK) Jbase hker'
        obtain ⟨ePush⟩ := nonempty_pushforward_unit_iso_of_iso (eK ≫ ιK)
          Jbase.subschemeι θB hθB
        have hP_Jbase_push : ProjectiveQuot.HasFibreHilbertPolynomial Q
            ((Scheme.Modules.pushforward Jbase.subschemeι).obj
              (Stacks.Ample.unitModule Jbase.subscheme)) :=
          ProjectiveQuotOverSpace.hasFibreHilbertPolynomial_of_iso
            hfp_eK ePush hP_eK
        haveI hJbase_flat : Flat (Jbase.subschemeι ≫
            (Stacks.AlgebraicGeometry.projectiveSpaceOver n (Spec (.of (AlgebraicClosure ↥(X.left.residueField x)))) ↘
              Spec (.of (AlgebraicClosure ↥(X.left.residueField x))))) := by
          have hpb := J.isPullback_subschemeMap_comap
            (Stacks.AlgebraicGeometry.projectiveSpaceOver n X.left ↘ X.left)
            (Stacks.AlgebraicGeometry.isPullback_projectiveSpaceOverMap n s)
          exact MorphismProperty.of_isPullback hpb hJ_flat
        haveI hJbase_lfp : LocallyOfFinitePresentation (Jbase.subschemeι ≫
            (Stacks.AlgebraicGeometry.projectiveSpaceOver n (Spec (.of (AlgebraicClosure ↥(X.left.residueField x)))) ↘
              Spec (.of (AlgebraicClosure ↥(X.left.residueField x))))) := by
          have hpb := J.isPullback_subschemeMap_comap
            (Stacks.AlgebraicGeometry.projectiveSpaceOver n X.left ↘ X.left)
            (Stacks.AlgebraicGeometry.isPullback_projectiveSpaceOverMap n s)
          exact MorphismProperty.of_isPullback hpb hJ_lfp
        have hJbase_fam : ProjectiveQuot.familyOfClosedImmersion Jbase.subschemeι ∈
            ProjectiveQuot.families n 1 (Spec (.of (AlgebraicClosure ↥(X.left.residueField x)))) :=
          familyOfClosedImmersion_mem' Jbase
        have hfpJbase : (ProjectiveQuot.quotient
            (ProjectiveQuot.familyOfClosedImmersion Jbase.subschemeι)).IsFinitePresentation :=
          hJbase_fam.1
        have hP_Jbase_quot : ProjectiveQuot.HasFibreHilbertPolynomial Q
            (ProjectiveQuot.quotient
              (ProjectiveQuot.familyOfClosedImmersion Jbase.subschemeι)) := by
          let eQ := ProjectiveQuot.quotientFamilyOfClosedImmersionIso Jbase.subschemeι
          have hfpPush : ((Scheme.Modules.pushforward Jbase.subschemeι).obj
              (Stacks.Ample.unitModule Jbase.subscheme)).IsFinitePresentation :=
            Stacks.SheafOfModules.IsFinitePresentation.of_iso hfpJbase eQ
          exact ProjectiveQuotOverSpace.hasFibreHilbertPolynomial_of_iso
            hfpPush eQ.symm hP_Jbase_push
        have hEqBase : ProjectiveQuot.baseChange s
            (ProjectiveQuot.familyOfClosedImmersion J.subschemeι) =
            ProjectiveQuot.familyOfClosedImmersion Jbase.subschemeι := by
          simpa only [Jbase] using
            (baseChange_familyOfClosedImmersion_idealSheaf (n := n) s J)
        have hfamBase : ProjectiveQuot.baseChange s
            (ProjectiveQuot.familyOfClosedImmersion J.subschemeι) ∈
            ProjectiveQuot.families n 1 (Spec (.of (AlgebraicClosure ↥(X.left.residueField x)))) :=
          ProjectiveQuot.baseChange_mem_families s hJ_fam
        have hPBase : ProjectiveQuot.HasFibreHilbertPolynomial Q
            (ProjectiveQuot.quotient (ProjectiveQuot.baseChange s
              (ProjectiveQuot.familyOfClosedImmersion J.subschemeι))) := by
          rw [hEqBase]
          exact hP_Jbase_quot
        have hmemBase : ProjectiveQuot.baseChange s
            (ProjectiveQuot.familyOfClosedImmersion J.subschemeι) ∈
            ProjectiveQuot.hilbertFamilies n 1 Q (Spec (.of (AlgebraicClosure ↥(X.left.residueField x)))) := by
          rw [ProjectiveQuot.mem_hilbertFamilies_iff]
          exact ⟨hfamBase, hPBase⟩
        have hrange := (Stacks.AlgebraicGeometry.C1590Private.baseChange_mem_hilbertFamilies_iff
          Q s hJ_fam).mp hmemBase
        have hmem := hrange ⟨default, rfl⟩
        rw [hpt] at hmem
        exact hmem deg
      exact ⟨hJ_flat, hJ_lfp, by
        rw [ProjectiveQuot.mem_hilbertFamilies_iff]
        exact ⟨hJ_fam, hJ_hilb⟩⟩
    have mkElem_surj : ∀ (T : (Over V.toScheme)ᵒᵖ) (I : G.obj T),
        ∃ l : T.unop ⟶ Over.mk (B'.ι ≫ h), mkElem T l = I := by
      intro T I
      set X := T.unop
      set wv := morphismRestrict w V
      set gE := graphEmbedding wv i hcomm X.hom
      have hgE_closed : IsClosedImmersion gE :=
        isClosedImmersion_graphEmbedding wv i hcomm X.hom
      set J := I.1.map gE
      have hProps := mkJ_props T I
      dsimp only at hProps
      obtain ⟨hJ_flat, hJ_lfp, hJ_mem⟩ := hProps
      have hJ_comap : J.comap gE = I.1 :=
        Stacks.AlgebraicGeometry.Scheme.IdealSheafData.comap_map_of_isClosedImmersion I.1 gE
      have hE_le_J : E.comap (projectiveSpaceOverMap n X.hom) ≤ J := by
        rw [hEdef, ← ker_graphEmbedding wv i hcomm X.hom]
        rw [← Scheme.IdealSheafData.map_bot gE]
        exact Scheme.IdealSheafData.map_mono gE bot_le
      obtain ⟨a, ⟨ha_h, ha_U⟩, ha_uniq⟩ :=
        huniv X.left X.hom J hJ_flat hJ_lfp hE_le_J hJ_mem
      have ha_mem : ∀ x : X.left, a x ∈ B'.carrier := by
        intro x
        let s : Spec (.of (AlgebraicClosure ↥(X.left.residueField x))) ⟶ X.left :=
          Spec.map (CommRingCat.ofHom
            (algebraMap ↥(X.left.residueField x) (AlgebraicClosure ↥(X.left.residueField x)))) ≫
            X.left.fromSpecResidueField x
        have hpt : s default = x := by
          change X.left.fromSpecResidueField x
            (Spec.map (CommRingCat.ofHom
              (algebraMap ↥(X.left.residueField x)
                (AlgebraicClosure ↥(X.left.residueField x)))) default) = x
          exact Scheme.fromSpecResidueField_apply x _
        let σ : Spec (.of (AlgebraicClosure ↥(X.left.residueField x))) ⟶ V.toScheme := s ≫ X.hom
        let wv := morphismRestrict w V
        let p : pullback wv σ ⟶ pullback X.hom wv :=
          pullback.lift (pullback.snd wv σ ≫ s) (pullback.fst wv σ) (by
            simp only [Category.assoc]
            exact pullback.condition.symm)
        have hp_fst : p ≫ pullback.fst X.hom wv = pullback.snd wv σ ≫ s :=
          pullback.lift_fst _ _ _
        have hp_snd : p ≫ pullback.snd X.hom wv = pullback.fst wv σ :=
          pullback.lift_snd _ _ _
        let z : I.1.subscheme ⟶ X.left :=
          I.1.subschemeι ≫ pullback.fst X.hom wv
        let ZK := pullback z s
        let eK : ZK ⟶ pullback wv σ := pullback.lift
          (pullback.fst z s ≫ I.1.subschemeι ≫ pullback.snd X.hom wv)
          (pullback.snd z s) (by
            rw [Category.assoc, Category.assoc, ← pullback.condition]
            change pullback.fst z s ≫ z ≫ X.hom = _
            rw [pullback.condition_assoc])
        have heK_fst : eK ≫ pullback.fst wv σ =
            pullback.fst z s ≫ I.1.subschemeι ≫ pullback.snd X.hom wv :=
          pullback.lift_fst _ _ _
        have heK_snd : eK ≫ pullback.snd wv σ = pullback.snd z s :=
          pullback.lift_snd _ _ _
        have hB := isPullback_fibre_subscheme wv X.hom s I.1 p hp_fst hp_snd
          eK heK_fst heK_snd
        haveI hEclosed : IsClosedImmersion eK :=
          MorphismProperty.of_isPullback hB.flip
            (inferInstance : IsClosedImmersion I.1.subschemeι)
        let J' : (Stacks.AlgebraicGeometry.projectiveSpaceOver n X.left).IdealSheafData :=
          U.comap (projectiveSpaceOverMap n a)
        have hJ'eq : J' = I.1.map gE := by
          dsimp only [J']
          rw [ha_U]
        let mB := Scheme.IdealSheafData.subschemeMap I.1 J' gE (le_of_eq hJ'eq)
        have hmB_sub : mB ≫ J'.subschemeι = I.1.subschemeι ≫ gE :=
          Scheme.IdealSheafData.subschemeMap_subschemeι I.1 J' gE (le_of_eq hJ'eq)
        have hmB_ker : (I.1.subschemeι ≫ gE).ker = J'.subschemeι.ker := by
          rw [Scheme.Hom.ker_comp, Scheme.IdealSheafData.ker_subschemeι,
            Scheme.IdealSheafData.ker_subschemeι]
          exact hJ'eq.symm
        have hmB_iso : IsIso mB :=
          IsClosedImmersion.isIso_of_ker_eq (I.1.subschemeι ≫ gE) J'.subschemeι
            mB hmB_sub hmB_ker
        have hcond := I.2.2.2 (AlgebraicClosure ↥(X.left.residueField x)) s
        dsimp only at hcond
        obtain ⟨hGPK, hBihom⟩ := hcond
        have hle : U ≤ J'.map (projectiveSpaceOverMap n a) := by
          dsimp only [J']
          exact Scheme.IdealSheafData.le_map_comap U (projectiveSpaceOverMap n a)
        let sm := Scheme.IdealSheafData.subschemeMap J' U
          (projectiveSpaceOverMap n a) hle
        have hsm_sub : sm ≫ U.subschemeι =
            J'.subschemeι ≫ projectiveSpaceOverMap n a :=
          Scheme.IdealSheafData.subschemeMap_subschemeι J' U
            (projectiveSpaceOverMap n a) hle
        let tp : Spec (.of (AlgebraicClosure ↥(X.left.residueField x))) ⟶ H := s ≫ a
        have htp_pt : tp default = a x := by
          simp [tp, hpt]
        let z' : J'.subscheme ⟶ X.left :=
          J'.subschemeι ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n X.left ↘ X.left)
        have h1sq : IsPullback sm z' g a := by
          have hproj : Stacks.AlgebraicGeometry.projectiveSpaceOver n X.left ↘ X.left =
              pullback.fst (terminal.from X.left) (terminal.from
                (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{u} n)) := rfl
          have h := U.isPullback_subschemeMap_comap
            (Stacks.AlgebraicGeometry.projectiveSpaceOver n H ↘ H)
            (Stacks.AlgebraicGeometry.isPullback_projectiveSpaceOverMap n a)
          rw [← hgdef] at h
          simpa only [sm, z', J', hproj] using h
        have hpaste : IsPullback (pullback.fst z' s ≫ sm) (pullback.snd z' s) g tp :=
          IsPullback.paste_horiz (IsPullback.of_hasPullback z' s) h1sq
        have hPfst : hpaste.isoPullback.hom ≫ pullback.fst g tp =
            pullback.fst z' s ≫ sm := hpaste.isoPullback_hom_fst
        have hPsnd : hpaste.isoPullback.hom ≫ pullback.snd g tp =
            pullback.snd z' s := hpaste.isoPullback_hom_snd
        have hγpH : projectiveSpaceOverMap n a ≫ pH =
            projectiveSpaceOverMap n X.hom := by
          dsimp [pH]
          rw [projectiveSpaceOverMap_comp n a h, ha_h]
        have hclaim1 : sm ≫ sU ≫ (E.comapIso pH).hom ≫
            pullback.snd pH E.subschemeι ≫ E.subschemeι =
            J'.subschemeι ≫ projectiveSpaceOverMap n X.hom := by
          have h1 : sU ≫ (E.comapIso pH).hom ≫ pullback.snd pH E.subschemeι ≫
              E.subschemeι = U.subschemeι ≫ pH := by
            show sU ≫ ((E.comapIso pH).hom ≫ pullback.snd pH E.subschemeι ≫
              E.subschemeι) = _
            rw [hEcE, ← Category.assoc, hsuE]
          rw [h1, ← Category.assoc, hsm_sub, Category.assoc, hγpH]
        have hR' : ((I.1.subschemeι ≫ pullback.snd X.hom wv) ≫ θ.hom) ≫
              E.subschemeι =
            (mB ≫ (sm ≫ sU ≫ (E.comapIso pH).hom ≫ pullback.snd pH E.subschemeι)) ≫
              E.subschemeι := by
          calc ((I.1.subschemeι ≫ pullback.snd X.hom wv) ≫ θ.hom) ≫ E.subschemeι
              = I.1.subschemeι ≫
                  (pullback.snd X.hom wv ≫ (θ.hom ≫ E.subschemeι)) := by
                simp only [Category.assoc]
            _ = I.1.subschemeι ≫ (pullback.snd X.hom wv ≫ i) := by rw [hθ]
            _ = I.1.subschemeι ≫ (gE ≫ projectiveSpaceOverMap n X.hom) := by
                rw [graphEmbedding_map]
            _ = (I.1.subschemeι ≫ gE) ≫ projectiveSpaceOverMap n X.hom := by
                simp only [Category.assoc]
            _ = (mB ≫ J'.subschemeι) ≫ projectiveSpaceOverMap n X.hom := by rw [hmB_sub]
            _ = mB ≫ (J'.subschemeι ≫ projectiveSpaceOverMap n X.hom) := by
                simp only [Category.assoc]
            _ = mB ≫ (sm ≫ sU ≫ (E.comapIso pH).hom ≫
                  pullback.snd pH E.subschemeι ≫ E.subschemeι) := by rw [← hclaim1]
            _ = (mB ≫ (sm ≫ sU ≫ (E.comapIso pH).hom ≫
                  pullback.snd pH E.subschemeι)) ≫ E.subschemeι := by
                simp only [Category.assoc]
        have hR := (cancel_mono E.subschemeι).mp hR'
        have hfinal : mB ≫ sm ≫ hu =
            (mB ≫ (sm ≫ sU ≫ (E.comapIso pH).hom ≫ pullback.snd pH E.subschemeι)) ≫
              θ.inv := by
          rw [hudef]
          simp only [Category.assoc]
        have hgoalA : mB ≫ sm ≫ hu =
            I.1.subschemeι ≫ pullback.snd X.hom wv := by
          rw [hfinal, ← hR, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        let g' : ZK ⟶ U.subscheme := pullback.fst z s ≫ mB ≫ sm
        have hqX : eK ≫ pullback.fst wv σ = g' ≫ hu := by
          rw [heK_fst]
          show pullback.fst z s ≫ I.1.subschemeι ≫ pullback.snd X.hom wv =
            (pullback.fst z s ≫ mB ≫ sm) ≫ hu
          rw [← hgoalA]
          simp only [Category.assoc]
        have hz : z = mB ≫ z' := by
          calc z = I.1.subschemeι ≫ pullback.fst X.hom wv := rfl
            _ = I.1.subschemeι ≫
                  (gE ≫ (Stacks.AlgebraicGeometry.projectiveSpaceOver n X.left ↘ X.left)) := by
                rw [← graphEmbedding_structure wv i hcomm X.hom]
            _ = (I.1.subschemeι ≫ gE) ≫
                  (Stacks.AlgebraicGeometry.projectiveSpaceOver n X.left ↘ X.left) := by
                simp only [Category.assoc]
            _ = (mB ≫ J'.subschemeι) ≫
                  (Stacks.AlgebraicGeometry.projectiveSpaceOver n X.left ↘ X.left) := by
                rw [hmB_sub]
            _ = mB ≫ z' := by
                dsimp only [z']
                simp only [Category.assoc]
        have hmapEq₁ : z ≫ 𝟙 X.left = mB ≫ z' := by
          rw [Category.comp_id]
          exact hz
        have hmapEq₂ : s ≫ 𝟙 X.left = 𝟙 (Spec (.of (AlgebraicClosure ↥(X.left.residueField x)))) ≫ s := by
          rw [Category.comp_id, Category.id_comp]
        have hw₁ : (asIso (pullback.map z s z' s mB (𝟙 (Spec (.of (AlgebraicClosure ↥(X.left.residueField x))))) (𝟙 X.left)
            hmapEq₁ hmapEq₂) ≪≫ hpaste.isoPullback).hom ≫ pullback.fst g tp = g' := by
          rw [Iso.trans_hom, asIso_hom, Category.assoc, hPfst, ← Category.assoc,
            Stacks.CategoryTheory.Limits.pullback.map_fst, Category.assoc]
        have hw₂ : (asIso (pullback.map z s z' s mB (𝟙 (Spec (.of (AlgebraicClosure ↥(X.left.residueField x))))) (𝟙 X.left)
            hmapEq₁ hmapEq₂) ≪≫ hpaste.isoPullback).hom ≫ pullback.snd g tp =
              pullback.snd z s := by
          rw [Iso.trans_hom, asIso_hom, Category.assoc, hPsnd,
            Stacks.CategoryTheory.Limits.pullback.map_snd, Category.comp_id]
        have hcommΓ : g' ≫ g = pullback.snd z s ≫ tp := by
          have hsq : sm ≫ g = z' ≫ a := h1sq.w
          show (pullback.fst z s ≫ mB ≫ sm) ≫ g = pullback.snd z s ≫ (s ≫ a)
          calc (pullback.fst z s ≫ mB ≫ sm) ≫ g
              = pullback.fst z s ≫ (mB ≫ (sm ≫ g)) := by simp only [Category.assoc]
            _ = pullback.fst z s ≫ (mB ≫ (z' ≫ a)) := by rw [hsq]
            _ = (pullback.fst z s ≫ (mB ≫ z')) ≫ a := by simp only [Category.assoc]
            _ = (pullback.fst z s ≫ z) ≫ a := by rw [← hz]
            _ = (pullback.snd z s ≫ s) ≫ a := by rw [pullback.condition]
            _ = pullback.snd z s ≫ (s ≫ a) := by simp only [Category.assoc]
        have hpull : IsPullback g' (eK ≫ pullback.snd wv σ) g tp := by
          rw [heK_snd]
          exact IsPullback.of_iso_pullback ⟨hcommΓ⟩
            (asIso (pullback.map z s z' s mB (𝟙 (Spec (.of (AlgebraicClosure ↥(X.left.residueField x))))) (𝟙 X.left)
              hmapEq₁ hmapEq₂) ≪≫ hpaste.isoPullback) hw₁ hw₂
        letI : (pullback wv σ).Over (Spec (.of (AlgebraicClosure ↥(X.left.residueField x)))) :=
          OverClass.ofHom (pullback.snd wv σ)
        haveI hGPK2 : IsGrothendieckProjective
            ((pullback wv σ) ↘ Spec (.of (AlgebraicClosure ↥(X.left.residueField x)))) :=
          isGrothendieckProjective_pullback_snd wv σ
        haveI hProperK : IsProper (pullback.snd wv σ) := inferInstance
        haveI hProperK2 : IsProper ((pullback wv σ) ↘ Spec (.of (AlgebraicClosure ↥(X.left.residueField x)))) := hProperK
        have hdimWK : topologicalKrullDim ↥(pullback wv σ) ≤ (n : WithBot ℕ∞) := by
          let γ₀ := Stacks.AlgebraicGeometry.projectiveSpaceOverMap n σ
          let Y := pullback i γ₀
          have hY := IsPullback.paste_vert (IsPullback.of_hasPullback i γ₀)
            (Stacks.AlgebraicGeometry.isPullback_projectiveSpaceOverMap n σ)
          rw [show pullback.fst (terminal.from ↑V) (terminal.from
              (Stacks.AlgebraicGeometry.projectiveSpaceAtUniverse.{u} n)) =
              Stacks.AlgebraicGeometry.projectiveSpaceOver n ↑V ↘ ↑V from rfl,
            hcomm] at hY
          have hdimY : topologicalKrullDim Y ≤ (n : WithBot ℕ∞) := by
            have hfCi : IsClosedImmersion (pullback.snd i γ₀) := inferInstance
            have hle : topologicalKrullDim Y ≤
                topologicalKrullDim (Stacks.AlgebraicGeometry.projectiveSpaceOver n
                  (Spec (.of (AlgebraicClosure ↥(X.left.residueField x))))) :=
              hfCi.isClosedEmbedding.isInducing.topologicalKrullDim_le
            exact hle.trans
              (Stacks.AlgebraicGeometry.topologicalKrullDim_projectiveSpaceOverRing (AlgebraicClosure ↥(X.left.residueField x)) n).le
          have heq : topologicalKrullDim Y = topologicalKrullDim ↥(pullback wv σ) :=
            IsHomeomorph.topologicalKrullDim_eq (Scheme.homeoOfIso hY.isoPullback)
              (Scheme.homeoOfIso hY.isoPullback).isHomeomorph
          rw [← heq]
          exact hdimY
        obtain ⟨Q₀, hQdeg, hvalues, hiff⟩ := exists_fibrePolynomial g hu L₁v L₂v (AlgebraicClosure ↥(X.left.residueField x)) tp
          eK (pullback.fst wv σ) g' hpull hqX n hdimWK default
        have hQp : Q₀ = poly := (hiff poly).mp hBihom
        change ∀ a' b' : ℕ, MvPolynomial.eval ![(a' : ℚ), (b' : ℚ)] poly =
          ((fibreCoherentEulerCharacteristic g (𝒢 a' b') (a x) : ℤ) : ℚ)
        intro a' b'
        rw [← hQp]
        have hv := hvalues a' b'
        rw [htp_pt] at hv
        simpa only [h𝒢def, hℳ₁def, hℳ₂def] using hv
      have hrange : Set.range a ⊆ Set.range B'.ι := by
        intro y hy
        obtain ⟨x, rfl⟩ := hy
        rw [Scheme.Opens.range_ι, ← TopologicalSpace.Opens.carrier_eq_coe B']
        exact ha_mem x
      let aB : X.left ⟶ B' := IsOpenImmersion.lift B'.ι a hrange
      have haB_fac : aB ≫ B'.ι = a := IsOpenImmersion.lift_fac B'.ι a hrange
      let l : T.unop ⟶ Over.mk (B'.ι ≫ h) := Over.homMk aB (by
        show aB ≫ (B'.ι ≫ h) = X.hom
        rw [← Category.assoc, haB_fac, ha_h])
      refine ⟨l, ?_⟩
      apply Subtype.ext
      rw [mkElem_ideal T l]
      change (U.comap (projectiveSpaceOverMap n (l.left ≫ B'.ι))).comap
        (graphEmbedding (morphismRestrict w V) i hcomm T.unop.hom) = I.1
      have hleft : l.left = aB := rfl
      rw [hleft, haB_fac, ha_U]
      exact hJ_comap
    have mkElem_inj : ∀ {T : (Over V.toScheme)ᵒᵖ}
        {l₁ l₂ : T.unop ⟶ Over.mk (B'.ι ≫ h)},
        mkElem T l₁ = mkElem T l₂ → l₁ = l₂ := by
      intro T l₁ l₂ hEq
      let X := T.unop
      let wv := morphismRestrict w V
      let gE := graphEmbedding wv i hcomm X.hom
      have hgE_closed : IsClosedImmersion gE :=
        isClosedImmersion_graphEmbedding wv i hcomm X.hom
      let a₁ : X.left ⟶ H := l₁.left ≫ B'.ι
      let a₂ : X.left ⟶ H := l₂.left ≫ B'.ι
      have ha₁_h : a₁ ≫ h = X.hom := by
        have hw := Over.w l₁
        change l₁.left ≫ (B'.ι ≫ h) = X.hom at hw
        change (l₁.left ≫ B'.ι) ≫ h = X.hom
        rw [Category.assoc]
        exact hw
      have ha₂_h : a₂ ≫ h = X.hom := by
        have hw := Over.w l₂
        change l₂.left ≫ (B'.ι ≫ h) = X.hom at hw
        change (l₂.left ≫ B'.ι) ≫ h = X.hom
        rw [Category.assoc]
        exact hw
      have hideal_eq : (mkElem T l₁).1 = (mkElem T l₂).1 :=
        congrArg Subtype.val hEq
      rw [mkElem_ideal T l₁, mkElem_ideal T l₂] at hideal_eq
      let J₁ : (Stacks.AlgebraicGeometry.projectiveSpaceOver n X.left).IdealSheafData :=
        U.comap (projectiveSpaceOverMap n a₁)
      let J₂ : (Stacks.AlgebraicGeometry.projectiveSpaceOver n X.left).IdealSheafData :=
        U.comap (projectiveSpaceOverMap n a₂)
      have hideal_eq' : J₁.comap gE = J₂.comap gE := by
        simpa only [J₁, J₂, a₁, a₂, gE, wv, X] using hideal_eq
      have hker_le : ∀ (a : X.left ⟶ H), a ≫ h = X.hom →
          gE.ker ≤ U.comap (projectiveSpaceOverMap n a) := by
        intro a ha
        have h1 := Scheme.IdealSheafData.comap_mono
          (projectiveSpaceOverMap n a) hEU
        dsimp only at h1
        have hmap : projectiveSpaceOverMap n a ≫ pH =
            projectiveSpaceOverMap n X.hom := by
          dsimp [pH]
          rw [projectiveSpaceOverMap_comp n a h, ha]
        rw [← Scheme.IdealSheafData.comap_comp, hmap] at h1
        have h2 : gE.ker = E.comap (projectiveSpaceOverMap n X.hom) := by
          rw [ker_graphEmbedding wv i hcomm X.hom, hEdef]
        rw [h2]
        exact h1
      have hJ₁_map : (J₁.comap gE).map gE = J₁ := by
        rw [AlgebraicGeometry.Scheme.IdealSheafData.map_comap_of_isClosedImmersion,
          sup_eq_left.mpr (hker_le a₁ ha₁_h)]
      have hJ₂_map : (J₂.comap gE).map gE = J₂ := by
        rw [AlgebraicGeometry.Scheme.IdealSheafData.map_comap_of_isClosedImmersion,
          sup_eq_left.mpr (hker_le a₂ ha₂_h)]
      have hJ_eq : J₁ = J₂ := by
        rw [← hJ₁_map, ← hJ₂_map, hideal_eq']
      have hP₁ := hilbert_of_map_to_H X.left X.hom a₁ ha₁_h
      dsimp only at hP₁
      obtain ⟨hJ₁_flat, hJ₁_lfp, hJ₁_mem⟩ := hP₁
      have hE_le_J₁ : E.comap (projectiveSpaceOverMap n X.hom) ≤ J₁ := by
        rw [hEdef, ← ker_graphEmbedding wv i hcomm X.hom]
        exact hker_le a₁ ha₁_h
      obtain ⟨a₁', ⟨ha₁'_h, ha₁'_U⟩, ha₁'_uniq⟩ :=
        huniv X.left X.hom J₁ hJ₁_flat hJ₁_lfp hE_le_J₁ hJ₁_mem
      have ha₁_eq : a₁' = a₁ := (ha₁'_uniq a₁ ⟨ha₁_h, rfl⟩).symm
      have ha₂_eq : a₂ = a₁ := by
        have ha₂_U : U.comap (projectiveSpaceOverMap n a₂) = J₁ := by
          rw [hJ_eq]
        exact (ha₁'_uniq a₂ ⟨ha₂_h, ha₂_U⟩).trans ha₁_eq
      have hr₁ : Set.range a₁ ⊆ Set.range B'.ι := by
        rintro y ⟨x, rfl⟩
        exact ⟨l₁.left x, rfl⟩
      have hr₂ : Set.range a₂ ⊆ Set.range B'.ι := by
        rintro y ⟨x, rfl⟩
        exact ⟨l₂.left x, rfl⟩
      have hleft : l₁.left = l₂.left := by
        have hlift : IsOpenImmersion.lift B'.ι a₁ hr₁ =
            IsOpenImmersion.lift B'.ι a₂ hr₂ := by
          apply IsOpenImmersion.lift_uniq B'.ι a₂ hr₂
          rw [IsOpenImmersion.lift_fac B'.ι a₁ hr₁]
          exact ha₂_eq.symm
        calc l₁.left = IsOpenImmersion.lift B'.ι a₁ hr₁ :=
              IsOpenImmersion.lift_uniq B'.ι a₁ hr₁ l₁.left rfl
          _ = IsOpenImmersion.lift B'.ι a₂ hr₂ := hlift
          _ = l₂.left :=
              (IsOpenImmersion.lift_uniq B'.ι a₂ hr₂ l₂.left rfl).symm
      apply Over.OverMorphism.ext
      exact hleft
    have mkElem_nat : ∀ {X Y : Over V.toScheme} (f : X ⟶ Y)
        (l : Y ⟶ Over.mk (B'.ι ≫ h)),
        mkElem (Opposite.op X) (f ≫ l) =
          G.map f.op (mkElem (Opposite.op Y) l) := by
      intro X Y f l
      let wv := morphismRestrict w V
      let a : Y.left ⟶ H := l.left ≫ B'.ι
      let b : pullback X.hom wv ⟶ pullback Y.hom wv :=
        ((Over.pullback wv).map f).left
      have hb_fst : b ≫ pullback.fst Y.hom wv =
          pullback.fst X.hom wv ≫ f.left :=
        Stacks.CategoryTheory.Over.pullback_map_left_comp_fst wv f
      have hb_snd : b ≫ pullback.snd Y.hom wv =
          pullback.snd X.hom wv :=
        Stacks.CategoryTheory.Over.pullback_map_left_comp_snd wv f
      have hgraph : b ≫ graphEmbedding wv i hcomm Y.hom =
          graphEmbedding wv i hcomm X.hom ≫
            Stacks.AlgebraicGeometry.projectiveSpaceOverMap n f.left :=
        graphEmbedding_comp wv i hcomm f.left Y.hom X.hom (Over.w f) b hb_fst hb_snd
      have hL : (mkElem (Opposite.op X) (f ≫ l)).1 =
          U.comap ((b ≫ graphEmbedding wv i hcomm Y.hom) ≫
            Stacks.AlgebraicGeometry.projectiveSpaceOverMap n a) := by
        rw [mkElem_ideal]
        rw [← Scheme.IdealSheafData.comap_comp]
        congr 1
        rw [show (f ≫ l).left ≫ B'.ι = f.left ≫ a from by
          change (f.left ≫ l.left) ≫ B'.ι = f.left ≫ (l.left ≫ B'.ι)
          simp only [Category.assoc]]
        rw [← Stacks.AlgebraicGeometry.projectiveSpaceOverMap_comp n f.left a]
        change graphEmbedding wv i hcomm X.hom ≫
            Stacks.AlgebraicGeometry.projectiveSpaceOverMap n f.left ≫
            Stacks.AlgebraicGeometry.projectiveSpaceOverMap n a =
          (b ≫ graphEmbedding wv i hcomm Y.hom) ≫
            Stacks.AlgebraicGeometry.projectiveSpaceOverMap n a
        dsimp only [wv] at hgraph ⊢
        rw [← Category.assoc]
        rw [← hgraph]
      have hmv : (G.map f.op (mkElem (Opposite.op Y) l)).1 =
          ((mkElem (Opposite.op Y) l).1).comap b := by
        change ((bihomogeneousHilbertSubfunctor (w ⁻¹ᵁ V).toScheme
          (morphismRestrict w V) L₁v L₂v poly).toFunctor.map f.op
          (mkElem (Opposite.op Y) l)).1 =
          ((mkElem (Opposite.op Y) l).1).comap
            ((Over.pullback (morphismRestrict w V)).map f).left
        rfl
      have hR : (G.map f.op (mkElem (Opposite.op Y) l)).1 =
          U.comap ((b ≫ graphEmbedding wv i hcomm Y.hom) ≫
            Stacks.AlgebraicGeometry.projectiveSpaceOverMap n a) := by
        rw [hmv, mkElem_ideal]
        rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp]
      apply Subtype.ext
      exact hL.trans hR.symm
    refine { homEquiv := ?_, homEquiv_comp := ?_ }
    · intro X
      exact Equiv.ofBijective (mkElem (Opposite.op X))
        ⟨fun l₁ l₂ h => mkElem_inj (T := Opposite.op X) h,
          mkElem_surj (Opposite.op X)⟩
    · intro X X' f g
      show mkElem (Opposite.op X) (f ≫ g) =
        G.map f.op (mkElem (Opposite.op X') g)
      exact mkElem_nat f g
  exact eG.ofIso Θ.symm

end HodgeAtoms.BihomogeneousHilbert
