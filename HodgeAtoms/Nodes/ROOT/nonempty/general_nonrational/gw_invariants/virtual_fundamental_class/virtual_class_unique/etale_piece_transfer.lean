module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.relative_obstruction_base_change_compatibility
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.Pullback
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.mk
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.str_app
import HodgeAtoms.Nodes.Concepts.piecewise_bf_overlap_theories
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_presentation_public.ofSmoothAtlas
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_etale_relative_base.relative_dm_cotangent_etale_base
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.compatible_theory_termwise
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.fibre_product_lift_etale
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.matching_witnesses
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_etale

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_presentation_partition
public import HodgeAtoms.Nodes.«def».chow.stack_rational_pushforward
import HodgeAtoms.Nodes.Concepts.piecewise_behrend_fantechi_class_independence
import HodgeAtoms.Nodes.«def».stack_layer.representable_open_immersion_is_etale

public section

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

/-- Complete the last square of a pasting over an identity so that its composite
is the prescribed cell. -/
theorem exists_final_identity_cell {𝓑 : Type*} [Bicategory 𝓑] {W B : 𝓑}
    {x x₁ x₂ y z : W ⟶ B} (a₁ : x ≅ x₁) (a₂ : x₁ ≅ x₂)
    (a₃ : x₂ ≅ y ≫ 𝟙 B) (c : x ≅ z ≫ 𝟙 B) :
    ∃ d : y ≅ z ≫ 𝟙 B, (a₁ ≪≫ a₂ ≪≫ a₃ ≪≫ whiskerRightIso d (𝟙 B) ≪≫ α_ z (𝟙 B) (𝟙 B)) ≪≫
      whiskerLeftIso z (λ_ (𝟙 B)) = c := by
  refine ⟨(ρ_ y).symm ≪≫ a₃.symm ≪≫ a₂.symm ≪≫ a₁.symm ≪≫ c, ?_⟩
  apply Iso.ext
  simp

local notation "Ps" Z:max => StackInGroupoids.toSchPseudofunctor Z

/-- Compatibility over the identity can be composed with a pullback on a piece
without changing the inclusion of the piece. -/
theorem RelativePerfectObstructionTheory.IsBaseChangeCompatible.restrict_piece
    {M W B : StackInGroupoids.{0}} {hM : IsDeligneMumford M}
    {hW : IsDeligneMumford W} {hB : IsAlgebraicStack B}
    {p q : Ps M ⟶ Ps B} {j : Ps W ⟶ Ps M} {f : Ps W ⟶ Ps B}
    {E : RelativePerfectObstructionTheory p hM hB}
    {G : RelativePerfectObstructionTheory q hM hB}
    {F : RelativePerfectObstructionTheory f hW hB}
    {e : 𝟙 (Ps M) ≫ p ≅ q ≫ 𝟙 (Ps B)}
    {d : j ≫ q ≅ f ≫ 𝟙 (Ps B)}
    (h : E.IsBaseChangeCompatible G (𝟙 (Ps M)) (𝟙 (Ps B)) e)
    (k : Nonempty (G.Pullback F j (𝟙 (Ps B)) d)) :
    ∃ c : j ≫ p ≅ f ≫ 𝟙 (Ps B), E.IsBaseChangeCompatible F j (𝟙 (Ps B)) c := by
  obtain ⟨u⟩ := k
  let i := 𝟙 (Ps B)
  let t := (α_ j (𝟙 (Ps M)) p ≪≫ whiskerLeftIso j e ≪≫ (α_ j q i).symm ≪≫
    whiskerRightIso d i ≪≫ α_ f i i) ≪≫ whiskerLeftIso f (λ_ i)
  have ht : E.IsBaseChangeCompatible F (j ≫ 𝟙 (Ps M)) i t :=
    h.trans t rfl ⟨u.comparison, u.commutes⟩
  let a := whiskerRightIso (ρ_ j) p
  refine ⟨a.symm ≪≫ t, ht.congr_left (ρ_ j) ?_⟩
  change a ≪≫ a.symm ≪≫ t = t
  exact Iso.ext (by simp only [Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc])

/-- Restrict compatible theories to an étale piece. The piece theory over the second
map can be chosen to have the same ranks and virtual class as the given one. -/
theorem exists_etale_piece_virtualClass_transfer
    {K : Type} [Field K] {M W B : StackOver (Spec (CommRingCat.of K))}
    {b : ℤ} {r₁ r₀ : ℕ}
    (hM : IsDeligneMumford M.X) (hW : IsSeparatedDMFiniteType W)
    (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom M B) (j : StackOver.Hom W M)
    (hj : IsRepresentableWith (HoldsViaSome @Etale) j.left)
    (f : StackOver.Hom W B)
    (e : (j.left ≫ p.left : Ps W.X ⟶ Ps B.X) ≅ f.left ≫ 𝟙 (Ps B.X))
    (E : RelativePerfectObstructionTheory p.left hM hB.1)
    (F : RelativePerfectObstructionTheory f.left hW.1 hB.1)
    (h : E.IsBaseChangeCompatible F j.left (𝟙 (Ps B.X)) e)
    (hF : BehrendFantechiConeWitness (E := F) hW hB f r₁ r₀) :
    let f' : StackOver.Hom W B := StackOver.Hom.mk' (j.left.vcomp p.left)
      (fun T x => (StackOver.Hom.str_app p T _).trans (StackOver.Hom.str_app j T x))
    ∃ (F' : RelativePerfectObstructionTheory f'.left hW.1 hB.1)
      (hF' : BehrendFantechiConeWitness (E := F') hW hB f' r₁ r₀),
      Nonempty (E.Pullback F' j.left (𝟙 B.X)
        (ρ_ (j.left ≫ p.left : Ps W.X ⟶ Ps B.X)).symm) ∧
      behrendFantechiVirtualClass hW hB f F hF = behrendFantechiVirtualClass hW hB f' F' hF' := by
  intro f'
  obtain ⟨atlas⟩ := hB.1.nonempty_smoothAtlas
  let P : RelativeDmCotangentPresentation f'.left :=
    RelativeDmCotangentPresentation.ofSmoothAtlas hW.1 hB.1 atlas
  let w := 𝟙 (Ps W.X)
  let i := 𝟙 (Ps B.X)
  let t := (ρ_ (j.left ≫ p.left : Ps W.X ⟶ Ps B.X)).symm
  let c := whiskerRightIso (λ_ (show Ps W.X ⟶ Ps M.X from j.left)) p.left ≪≫ t
  obtain ⟨d, hd⟩ := exists_final_identity_cell
    (α_ w j.left p.left) (whiskerLeftIso w e) (α_ w f.left i).symm c
  have etale : IsRepresentableWith (HoldsViaSome @Etale) i :=
    isRepresentableEtale_of_isFiberwiseEquiv _ (StackInGroupoids.Hom.isFiberwiseEquiv_id B.X)
  have hκ := relativeDmCotangent_etaleBase_isIso hW.1 hB.1 hB.1 f.left f'.left i d etale
    F.presentation P
  obtain ⟨F', -, compat, ranks, termwise⟩ :=
    RelativePerfectObstructionTheory.exists_compatibleBaseChange_termwise_of_comparison
      (hX' := hW.1) (hB' := hB.1) F w i d P
      ((DerivedCategory.homologyFunctor _ 0).mapIso (@asIso _ _ _ _ _ hκ)).isIso_hom
      (@IsIso.epi_of_iso _ _ _ _ _
        ((DerivedCategory.homologyFunctor _ (-1)).mapIso (@asIso _ _ _ _ _ hκ)).isIso_hom)
  obtain ⟨_, hF', _⟩ := bfConeWitnesses_matching hW hW hB hB f f'
    (𝟙 (StackOver.toOver W)) (𝟙 (StackOver.toOver B)) d
    (isRepresentableEtale_lift_of_etale f.left i w f'.left d
      (isRepresentableEtale_of_isFiberwiseEquiv _ (StackInGroupoids.Hom.isFiberwiseEquiv_id W.X))
      etale) (isRepresentableFlat_of_isRepresentableEtale etale) F hF.geometry F' compat
    (ranks r₁ r₀ hF.geometry.ranks) termwise
  refine ⟨F', hF', ?_, behrendFantechiVirtualClass_etaleRelativeBase hW hB hB f f'
    (𝟙 (StackOver.toOver B)) d etale F F' compat hF hF'⟩
  have hc : E.IsBaseChangeCompatible F' (w ≫ j.left) i c :=
    RelativePerfectObstructionTheory.IsBaseChangeCompatible.trans c hd h compat
  obtain ⟨u, hu⟩ := hc.congr_left (λ_ (show Ps W.X ⟶ Ps M.X from j.left)) (e₂ := t) rfl
  exact ⟨⟨relativeDmCotangent_etale_isIso hM hW.1 hB.1 p.left j.left hj
    E.presentation F'.presentation, u, hu⟩⟩

open scoped BigOperators

local notation "DM" X => IsDeligneMumford (StackOver.X X) ∧
  dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X

/-- The piecewise virtual class is independent of the map to the smooth base when
the obstruction theories are compatible over the two identities. -/
theorem piecewiseBehrendFantechiClass_of_compatible_maps
    {K : Type} [Field K]
    {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ}
    (hX : DM X) (hB : SmoothAlgebraicStackOfDimension B b) (pOver : StackOver.Hom X B)
    (pOther : StackOver.Hom X B)
    (pot₁ : RelativePerfectObstructionTheory pOver.left hX.1 hB.1)
    (pot₂ : RelativePerfectObstructionTheory pOther.left hX.1 hB.1)
    (cell : (𝟙 (Ps X.X) ≫ pOver.left : Ps X.X ⟶ Ps B.X) ≅ pOther.left ≫ 𝟙 (Ps B.X))
    (compat : pot₁.IsBaseChangeCompatible pot₂ (𝟙 (Ps X.X)) (𝟙 (Ps B.X)) cell)
    {κ₁ : Type} [Fintype κ₁]
    (part₁ : ConePresentationPartition X κ₁)
    (hP₁ : ∀ i : κ₁, DM ((part₁.piece i).toStackOver X))
    (hPr₁ : ∀ i : κ₁, IsProperMorphismDMStacks (hP₁ i) hX ((part₁.piece i).inclusionOver X))
    (r₁ r₀ : κ₁ → ℕ)
    (potPiece₁ : ∀ i : κ₁,
      RelativePerfectObstructionTheory
        (((part₁.piece i).inclusionOver X).left.vcomp pOver.left) (hP₁ i).1 hB.1)
    (hCone₁ : ∀ i : κ₁,
      BehrendFantechiConeWitness (E := potPiece₁ i) (hP₁ i) hB
        (StackOver.Hom.mk' (((part₁.piece i).inclusionOver X).left.vcomp pOver.left) (fun T x =>
          (StackOver.Hom.str_app pOver T _).trans
            (StackOver.Hom.str_app ((part₁.piece i).inclusionOver X) T x)))
        (r₁ i) (r₀ i))
    (hPull₁ : ∀ i : κ₁,
      Nonempty (pot₁.Pullback (potPiece₁ i)
        ((part₁.piece i).inclusionOver X).left (𝟙 B.X)
        (Bicategory.rightUnitor (((part₁.piece i).inclusionOver X).left ≫ pOver.left :
          ((part₁.piece i).toStackOver X).X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor)).symm))
    {κ₂ : Type} [Fintype κ₂]
    (part₂ : ConePresentationPartition X κ₂)
    (hP₂ : ∀ j : κ₂, DM ((part₂.piece j).toStackOver X))
    (hPr₂ : ∀ j : κ₂, IsProperMorphismDMStacks (hP₂ j) hX ((part₂.piece j).inclusionOver X))
    (s₁ s₀ : κ₂ → ℕ)
    (potPiece₂ : ∀ j : κ₂,
      RelativePerfectObstructionTheory
        (((part₂.piece j).inclusionOver X).left.vcomp pOther.left) (hP₂ j).1 hB.1)
    (hCone₂ : ∀ j : κ₂,
      BehrendFantechiConeWitness (E := potPiece₂ j) (hP₂ j) hB
        (StackOver.Hom.mk' (((part₂.piece j).inclusionOver X).left.vcomp pOther.left) (fun T x =>
          (StackOver.Hom.str_app pOther T _).trans
            (StackOver.Hom.str_app ((part₂.piece j).inclusionOver X) T x)))
        (s₁ j) (s₀ j))
    (hPull₂ : ∀ j : κ₂,
      Nonempty (pot₂.Pullback (potPiece₂ j)
        ((part₂.piece j).inclusionOver X).left (𝟙 B.X)
        (Bicategory.rightUnitor (((part₂.piece j).inclusionOver X).left ≫ pOther.left :
          ((part₂.piece j).toStackOver X).X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor)).symm))
    (k : ℤ) :
    (∑ i : κ₁,
      chowProperPushforward K k (hP₁ i) hX ((part₁.piece i).inclusionOver X) (hPr₁ i)
        (if hk : b + (r₀ i : ℤ) - (r₁ i : ℤ) = k then
          cast (congrArg (rationalChowGroup ((part₁.piece i).toStackOver X).X) hk)
            (behrendFantechiVirtualClass (hP₁ i) hB
              (StackOver.Hom.mk' (((part₁.piece i).inclusionOver X).left.vcomp pOver.left)
                (fun T x => (StackOver.Hom.str_app pOver T _).trans
                  (StackOver.Hom.str_app ((part₁.piece i).inclusionOver X) T x)))
              (potPiece₁ i) (hCone₁ i))
        else 0)) =
    (∑ j : κ₂,
      chowProperPushforward K k (hP₂ j) hX ((part₂.piece j).inclusionOver X) (hPr₂ j)
        (if hk : b + (s₀ j : ℤ) - (s₁ j : ℤ) = k then
          cast (congrArg (rationalChowGroup ((part₂.piece j).toStackOver X).X) hk)
            (behrendFantechiVirtualClass (hP₂ j) hB
              (StackOver.Hom.mk' (((part₂.piece j).inclusionOver X).left.vcomp pOther.left)
                (fun T x => (StackOver.Hom.str_app pOther T _).trans
                  (StackOver.Hom.str_app ((part₂.piece j).inclusionOver X) T x)))
              (potPiece₂ j) (hCone₂ j))
        else 0)) := by
  classical
  let pieceMap (p : StackOver.Hom X B) (j : κ₂) :
      StackOver.Hom ((part₂.piece j).toStackOver X) B :=
    StackOver.Hom.mk' (((part₂.piece j).inclusionOver X).left.vcomp p.left)
      (fun T x => (StackOver.Hom.str_app p T _).trans
        (StackOver.Hom.str_app ((part₂.piece j).inclusionOver X) T x))
  have move (j : κ₂) :
      ∃ (F : RelativePerfectObstructionTheory (pieceMap pOver j).left (hP₂ j).1 hB.1)
        (w : BehrendFantechiConeWitness (E := F) (hP₂ j) hB (pieceMap pOver j) (s₁ j) (s₀ j)),
        Nonempty (pot₁.Pullback F ((part₂.piece j).inclusionOver X).left (𝟙 B.X)
          (Bicategory.rightUnitor (((part₂.piece j).inclusionOver X).left ≫ pOver.left :
            ((part₂.piece j).toStackOver X).X.toSchPseudofunctor ⟶ B.X.toSchPseudofunctor)).symm) ∧
        behrendFantechiVirtualClass (hP₂ j) hB (pieceMap pOther j) (potPiece₂ j) (hCone₂ j) =
          behrendFantechiVirtualClass (hP₂ j) hB (pieceMap pOver j) F w := by
    obtain ⟨c, hc⟩ := compat.restrict_piece (hPull₂ j)
    exact exists_etale_piece_virtualClass_transfer hX.1 (hP₂ j) hB pOver
      ((part₂.piece j).inclusionOver X)
      (isRepresentableWith_etale_of_representableOpenImmersion (part₂.isOpen j))
      (pieceMap pOther j) c pot₁ (potPiece₂ j) hc (hCone₂ j)
  choose pieces cones hpull heq using move
  refine (piecewiseBehrendFantechiClass_independence hX hB pOver pot₁ pot₁ rfl
    (Iso.refl _) ((Category.id_comp pot₁.morphism).trans (Category.comp_id pot₁.morphism).symm)
    part₁ hP₁ hPr₁ r₁ r₀ potPiece₁ hCone₁ hPull₁
    part₂ hP₂ hPr₂ s₁ s₀ pieces cones hpull k).trans ?_
  apply Finset.sum_congr rfl
  intro j _
  have h := heq j
  dsimp only [pieceMap] at h
  simp only [h]

/-- A comparison of the presented obstruction arrows induces compatibility of
any theories realizing them, independently of the chosen resolution isomorphisms. -/
theorem RelativePerfectObstructionTheory.IsBaseChangeCompatible.of_presented_arrows
    {X X' B B' : StackInGroupoids.{0}}
    {hX : IsDeligneMumford X} {hX' : IsDeligneMumford X'}
    {hB : IsAlgebraicStack B} {hB' : IsAlgebraicStack B'}
    {p : Ps X ⟶ Ps B} {p' : Ps X' ⟶ Ps B'}
    (E : RelativePerfectObstructionTheory p hX hB)
    (E' : RelativePerfectObstructionTheory p' hX' hB')
    (g : Ps X' ⟶ Ps X) (i : Ps B' ⟶ Ps B) (e : g ≫ p ≅ p' ≫ i)
    (I : RelativeDmCotangentPresentation p) (I' : RelativeDmCotangentPresentation p')
    (A : DerivedCategory (DifferentialStackModules X))
    (A' : DerivedCategory (DifferentialStackModules X'))
    (φ : A ⟶ I.cotangentObject hX hB) (φ' : A' ⟶ I'.cotangentObject hX' hB')
    (real : ∃ (h : E.presentation = I) (u : DerivedCategory.Q.obj E.resolution ≅ A),
      u.hom ≫ φ = E.morphism ≫ eqToHom (congrArg (fun P => P.cotangentObject hX hB) h))
    (real' : ∃ (h : E'.presentation = I') (v : DerivedCategory.Q.obj E'.resolution ≅ A'),
      v.hom ≫ φ' = E'.morphism ≫ eqToHom (congrArg (fun P => P.cotangentObject hX' hB') h))
    (eps : (dmStackDerivedPullback g hX hX').obj A ≅ A')
    (comm : eps.hom ≫ φ' = (dmStackDerivedPullback g hX hX').map φ ≫
      (RelativeDmCotangentDescent hX hX' hB hB' p p' g i e I I').val) :
    E.IsBaseChangeCompatible E' g i e := by
  obtain ⟨hp, u, hu⟩ := real
  obtain ⟨hp', v, hv⟩ := real'
  subst I
  subst I'
  simp only [eqToHom_refl, Category.comp_id] at hu hv
  refine ⟨(dmStackDerivedPullback g hX hX').mapIso u ≪≫ eps ≪≫ v.symm, ?_⟩
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
    Category.assoc, ← hv, Iso.inv_hom_id_assoc, comm, ← Category.assoc, ← Functor.map_comp, hu]

end HodgeAtoms.Stack
