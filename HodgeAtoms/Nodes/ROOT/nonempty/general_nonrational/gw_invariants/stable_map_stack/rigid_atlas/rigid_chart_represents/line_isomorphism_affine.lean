module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.data_leaf1.data_leaf2
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import TauCeti.AlgebraicGeometry.Morphisms.Separated

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.data_leaf1.data_leaf2.site_representability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor.data_leaf1.data_leaf2.site_module_comparison
import StacksFrontier.AlgebraicGeometry.Quot.AffineFinitePresentationClosure
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf
import StacksFrontier.AlgebraicGeometry.Topologies.Fppf.ContainingSet
import StacksFrontier.AlgebraicGeometry.Size.AffineMorphism
import StacksFrontier.AlgebraicGeometry.Size.Basic
import StacksFrontier.AlgebraicGeometry.Size.FiniteType
import TauCeti.AlgebraicGeometry.Descent.QuasicoherentSheaf.Basic

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.hilbert_graph_frame_scheme.frame_torsor

namespace HodgeAtoms.Stack

/-- A representation on the image of a fully faithful functor gives a universal element. -/
private theorem exists_universal_element_of_iso' {D A : Type*} [Category.{0} D] [Category.{0} A]
    (J : D ⥤ A) (hJ : J.FullyFaithful) (F : Aᵒᵖ ⥤ Type 0) (w : D)
    (e : J.op ⋙ F ≅ J.op ⋙ yoneda.obj (J.obj w)) :
    ∃ ξ : F.obj (Opposite.op (J.obj w)), ∀ t : D,
      Function.Bijective (fun a : J.obj t ⟶ J.obj w => F.map a.op ξ) := by
  refine ⟨e.inv.app (Opposite.op w) (𝟙 (J.obj w)), fun t => ?_⟩
  have key : (fun a : J.obj t ⟶ J.obj w =>
      F.map a.op (e.inv.app (Opposite.op w) (𝟙 (J.obj w)))) =
      fun a => e.inv.app (Opposite.op t) a := by
    funext a
    have h := NatTrans.naturality_apply e.inv (hJ.preimage a).op (𝟙 (J.obj w))
    have h' : F.map (J.map (hJ.preimage a)).op (e.inv.app (Opposite.op w) (𝟙 (J.obj w))) =
        e.inv.app (Opposite.op t) (J.map (hJ.preimage a) ≫ 𝟙 (J.obj w)) := h.symm
    simpa only [hJ.map_preimage, Category.comp_id] using h'
  rw [key]
  exact ((e.app (Opposite.op t)).symm.toEquiv).bijective

/-- A scheme affine and of finite type over an object of a big fppf site lies in the site. -/
private theorem contains_of_affine_finiteType' (B : Stacks.AlgebraicGeometry.BigFppfSite.{0})
    {X S : Scheme.{0}} (f : X ⟶ S) [IsAffineHom f] [LocallyOfFiniteType f]
    (hS : B.Contains S) : B.Contains X := by
  refine B.contains_of_isAffineHom f hS (μ := Stacks.AlgebraicGeometry.Scheme.size S) hS
    (fun U => ?_)
  have hU : IsAffineOpen (f ⁻¹ᵁ U.val) := U.property.preimage f
  have hFT := f.finiteType_appLE U.property hU le_rfl
  let _ : Algebra Γ(S, U.val) Γ(X, f ⁻¹ᵁ U.val) := (f.appLE U.val _ le_rfl).hom.toAlgebra
  have : Algebra.FiniteType Γ(S, U.val) Γ(X, f ⁻¹ᵁ U.val) := hFT
  exact (Stacks.Cardinal.mk_le_of_algebra_finiteType Γ(S, U.val) Γ(X, f ⁻¹ᵁ U.val)).trans
    (max_le (Stacks.AlgebraicGeometry.Scheme.aleph0_le_size S)
      (Stacks.AlgebraicGeometry.Scheme.mk_sections_le_size S U))

/-- Moving a universal element from one family of test objects to another. -/
private theorem bijective_of_universal_element_transfer' {A : Type*} [Category A]
    (F : Aᵒᵖ ⥤ Type*) {W W' : A} (ξ : F.obj (Opposite.op W)) (ξ' : F.obj (Opposite.op W'))
    (P P' : A → Prop)
    (h : ∀ T, P T → Function.Bijective (fun a : T ⟶ W => F.map a.op ξ))
    (h' : ∀ T, P' T → Function.Bijective (fun a : T ⟶ W' => F.map a.op ξ'))
    (hW : P W) (hW' : P W') (kW : P' W) (kW' : P' W') (T : A) (hT : P' T) :
    Function.Bijective (fun a : T ⟶ W => F.map a.op ξ) := by
  obtain ⟨a, ha⟩ := (h W' hW').2 ξ'
  obtain ⟨b, hb⟩ := (h' W kW).2 ξ
  have ha' : F.map a.op ξ = ξ' := ha
  have hb' : F.map b.op ξ' = ξ := hb
  have hba : b ≫ a = 𝟙 W := (h W hW).1 (by simp [ha', hb'])
  have hab : a ≫ b = 𝟙 W' := (h' W' kW').1 (by simp [ha', hb'])
  constructor
  · intro x y hxy
    have hxy' : F.map x.op ξ = F.map y.op ξ := hxy
    have : x ≫ b = y ≫ b := (h' T hT).1 (by simp [hb', hxy'])
    calc x = (x ≫ b) ≫ a := by simp [hba]
      _ = (y ≫ b) ≫ a := by rw [this]
      _ = y := by simp [hba]
  · intro t
    obtain ⟨c, hc⟩ := (h' T hT).2 t
    exact ⟨c ≫ a, by simpa [ha'] using hc⟩

/-- A universal element for all test objects represents the functor. -/
private def representableByOfUniversalElement' {A : Type*} [Category A]
    (F : Aᵒᵖ ⥤ Type*) {W : A} (ξ : F.obj (Opposite.op W))
    (h : ∀ T, Function.Bijective (fun a : T ⟶ W => F.map a.op ξ)) : F.RepresentableBy W where
  homEquiv {T} := Equiv.ofBijective _ (h T)
  homEquiv_comp f g := by simp

/-- On the test schemes of one big fppf site containing `C` and `S`, the relative Hom
functor of two invertible sheaves is represented by a scheme affine and locally of
finite presentation over `S` (Stacks 08K6 read over schemes). -/
private theorem exists_homRepresenting_of_site'
    (B : Stacks.AlgebraicGeometry.BigFppfSite.{0}) (S C : Scheme.{0})
    (hS : B.Contains S) (hC : B.Contains C) (π : C ⟶ S)
    [TauCeti.AlgebraicGeometry.FamilyOfCurves π]
    (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf C) :
    ∃ W : Over S, AlgebraicGeometry.IsAffineHom W.hom ∧
      AlgebraicGeometry.LocallyOfFinitePresentation W.hom ∧ B.Contains W.left ∧
      Nonempty (((Stacks.AlgebraicGeometry.Space.toSchemeOver B S hS).op ⋙
          ((Over.pullback π).op ⋙
            TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor.presheafHom L.obj M.obj)) ≅
        ((Stacks.AlgebraicGeometry.Space.toSchemeOver B S hS).op ⋙ yoneda.obj W)) := by
  obtain ⟨W, haff, hlfp, ⟨e₁⟩⟩ :=
    exists_relHom_representing_of_site B S C hS hC π L M
  obtain ⟨e₂⟩ := nonempty_siteHom_iso B S C hS hC π L.obj M.obj inferInstance inferInstance
  refine ⟨(Stacks.AlgebraicGeometry.Space.toSchemeOver B S hS).obj W, haff, hlfp,
    W.left.property, ⟨?_⟩⟩
  exact ((Functor.FullyFaithful.ofFullyFaithful uliftFunctor.{1, 0}).whiskeringRight
    _).preimageIso (e₂ ≪≫ e₁.symm ≪≫ Functor.isoWhiskerRight
      (Stacks.AlgebraicGeometry.Space.toSchemeOverYonedaObjIso B S hS W) uliftFunctor.{1, 0})

/-- The site statement with a universal element. -/
private theorem exists_universal_of_site' (B : Stacks.AlgebraicGeometry.BigFppfSite.{0})
    (S C : Scheme.{0}) (hS : B.Contains S) (hC : B.Contains C) (π : C ⟶ S)
    [TauCeti.AlgebraicGeometry.FamilyOfCurves π]
    (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf C) :
    ∃ (W : Over S) (_ : IsAffineHom W.hom) (_ : LocallyOfFinitePresentation W.hom)
      (ξ : ((Over.pullback π).op ⋙ TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor.presheafHom
        L.obj M.obj).obj (Opposite.op W)),
      ∀ T : Over S, B.Contains T.left → Function.Bijective (fun a : T ⟶ W =>
        ((Over.pullback π).op ⋙ TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor.presheafHom
          L.obj M.obj).map a.op ξ) := by
  obtain ⟨W, haff, hlfp, hW, ⟨e⟩⟩ := exists_homRepresenting_of_site' B S C hS hC π L M
  obtain ⟨ξ, hξ⟩ := exists_universal_element_of_iso'
    (Stacks.AlgebraicGeometry.Space.toSchemeOver B S hS)
    (Stacks.AlgebraicGeometry.Space.toSchemeOverFullyFaithful B S hS) _
    (Stacks.AlgebraicGeometry.siteObject B S hS hW W.hom) e
  exact ⟨W, haff, hlfp, ξ, fun T hT =>
    hξ (Stacks.AlgebraicGeometry.siteObject B S hS hT T.hom)⟩

/-- The presheaf of morphisms between the pullbacks of two invertible sheaves on a proper
flat locally finitely presented curve family is representable by a scheme affine and
locally of finite presentation over the base. -/
private theorem presheafHom_representing_affine (C S : Scheme.{0}) (π : C ⟶ S)
    [TauCeti.AlgebraicGeometry.FamilyOfCurves π]
    (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf C) :
    ∃ W : Over S, IsAffineHom W.hom ∧ LocallyOfFinitePresentation W.hom ∧
      Nonempty (((Over.pullback π).op ⋙
        TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor.presheafHom L.obj M.obj).RepresentableBy W) := by
  obtain ⟨B, hB⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing ({S, C} : Set Scheme.{0})
  have hS : B.Contains S := hB S (by simp)
  obtain ⟨W, haff, hlfp, ξ, hξ⟩ := exists_universal_of_site' B S C hS (hB C (by simp)) π L M
  refine ⟨W, haff, hlfp, ⟨representableByOfUniversalElement' _ ξ fun T => ?_⟩⟩
  obtain ⟨B', hB'⟩ := Stacks.AlgebraicGeometry.BigFppfSite.exists_containing
    ({S, C, T.left} : Set Scheme.{0})
  have hS' : B'.Contains S := hB' S (by simp)
  obtain ⟨W', _, _, ξ', hξ'⟩ := exists_universal_of_site' B' S C hS' (hB' C (by simp)) π L M
  exact bijective_of_universal_element_transfer' _ ξ ξ' (fun T => B.Contains T.left)
    (fun T => B'.Contains T.left) hξ hξ' (contains_of_affine_finiteType' B W.hom hS)
    (contains_of_affine_finiteType' B W'.hom hS) (contains_of_affine_finiteType' B' W.hom hS')
    (contains_of_affine_finiteType' B' W'.hom hS') T (hB' T.left (by simp))

/-- A binary product in `Over S` of two schemes affine and locally of finite type over `S`
is affine and locally of finite type over `S`. -/
private theorem prod_hom_isAffineHom_locallyOfFiniteType {S : Scheme.{0}} (A B : Over S)
    (hA : IsAffineHom A.hom) (hB : IsAffineHom B.hom)
    (hAf : LocallyOfFiniteType A.hom) (hBf : LocallyOfFiniteType B.hom) :
    IsAffineHom (A ⨯ B).hom ∧ LocallyOfFiniteType (A ⨯ B).hom := by
  haveI := hA; haveI := hB; haveI := hAf; haveI := hBf
  haveI hpf : IsAffineHom (Limits.pullback.fst A.hom B.hom) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (IsPullback.of_hasPullback A.hom B.hom).flip hB
  have hw : (Limits.prod.fst (X := A) (Y := B)).left ≫ A.hom = (A ⨯ B).hom := Over.w _
  refine ⟨?_, ?_⟩
  · rw [← hw, ← Over.prodLeftIsoPullback_hom_fst A B]
    infer_instance
  · rw [← hw, ← Over.prodLeftIsoPullback_hom_fst A B]
    infer_instance


/-- **The section equalizer of representable functors, with affine-locally-of-finite-type
bounds.** As in `sectionEqualizerRepresentableBy_of_representableBy` (private in another
file), but the representing object is built as an equalizer in `Over S` of the morphism
classifying `φ` against the morphism from the terminal object classifying `σ`; its structure
map is a closed immersion composed with `A.hom`, hence affine and locally of finite type. -/
private theorem sectionEqualizerRepresentableBy_affine' {S : Scheme.{0}}
    {R₁ R₂ : (Over S)ᵒᵖ ⥤ Type 0} {A B : Over S}
    (e₁ : R₁.RepresentableBy A) (e₂ : R₂.RepresentableBy B)
    (φ : R₁ ⟶ R₂) (σ : ∀ T : Over S, R₂.obj (Opposite.op T))
    (hσ : ∀ {T U : Over S} (g : U ⟶ T), R₂.map g.op (σ T) = σ U)
    (hAaff : IsAffineHom A.hom) (hAlft : LocallyOfFiniteType A.hom)
    (hBaff : IsAffineHom B.hom) :
    ∃ P : Over S, IsAffineHom P.hom ∧ LocallyOfFiniteType P.hom ∧
      Nonempty ((Stacks.AlgebraicGeometry.Space.sectionEqualizerFunctor R₁ R₂ φ
        (fun T => σ T.unop) (fun {T T'} f => hσ f.unop)).RepresentableBy P) := by
  haveI := hAaff; haveI := hAlft; haveI := hBaff
  let Φ : A ⟶ B := e₂.homEquiv.symm (φ.app (Opposite.op A) (e₁.homEquiv (𝟙 A)))
  let sig : (⊤_ (Over S)) ⟶ B := e₂.homEquiv.symm (σ (⊤_ (Over S)))
  let sigTerm : A ⟶ B := Limits.terminal.from A ≫ sig
  have hΦ : e₂.homEquiv Φ = φ.app (Opposite.op A) (e₁.homEquiv (𝟙 A)) :=
    e₂.homEquiv.apply_symm_apply _
  have hsig : e₂.homEquiv sig = σ (⊤_ (Over S)) := e₂.homEquiv.apply_symm_apply _
  have hsigTerm : sigTerm = Limits.terminal.from A ≫ sig := rfl
  refine ⟨equalizer Φ sigTerm, ?_, ?_, ⟨{
    homEquiv := {
      toFun := fun t => ⟨e₁.homEquiv (t ≫ equalizer.ι Φ sigTerm), by
        calc φ.app (Opposite.op _) (e₁.homEquiv (t ≫ equalizer.ι Φ sigTerm))
            = R₂.map t.op (φ.app (Opposite.op _)
                (e₁.homEquiv (equalizer.ι Φ sigTerm))) := by
              rw [e₁.homEquiv_comp]
              exact NatTrans.naturality_apply φ t.op _
          _ = R₂.map t.op (R₂.map (equalizer.ι Φ sigTerm).op
                (φ.app (Opposite.op A) (e₁.homEquiv (𝟙 A)))) := by
              congr 1
              have hfst : e₁.homEquiv (equalizer.ι Φ sigTerm) =
                  R₁.map (equalizer.ι Φ sigTerm).op (e₁.homEquiv (𝟙 A)) := by
                conv_lhs => rw [← Category.comp_id (equalizer.ι Φ sigTerm)]
                exact e₁.homEquiv_comp _ _
              rw [hfst]
              exact NatTrans.naturality_apply φ _ _
          _ = R₂.map t.op (R₂.map (equalizer.ι Φ sigTerm).op (e₂.homEquiv Φ)) := by
              rw [hΦ]
          _ = e₂.homEquiv ((t ≫ equalizer.ι Φ sigTerm) ≫ Φ) := by
              rw [e₂.homEquiv_comp]
              show R₂.map t.op (R₂.map (equalizer.ι Φ sigTerm).op (e₂.homEquiv Φ)) =
                R₂.map ((equalizer.ι Φ sigTerm).op ≫ t.op) (e₂.homEquiv Φ)
              rw [CategoryTheory.Functor.map_comp_apply]
          _ = e₂.homEquiv ((t ≫ equalizer.ι Φ sigTerm) ≫ sigTerm) := by
              congr 1
              rw [Category.assoc, equalizer.condition, ← Category.assoc]
          _ = e₂.homEquiv (Limits.terminal.from _ ≫ sig) := by
              congr 1
              show (t ≫ equalizer.ι Φ sigTerm) ≫ (Limits.terminal.from A ≫ sig) = _
              rw [← Category.assoc]
              congr 1
              exact Limits.terminal.hom_ext _ _
          _ = σ _ := by
              rw [e₂.homEquiv_comp, hsig]
              exact hσ (Limits.terminal.from _)⟩,
      invFun := fun x => equalizer.lift (e₁.homEquiv.symm x.val) (by
        apply e₂.homEquiv.injective
        calc e₂.homEquiv (e₁.homEquiv.symm x.val ≫ Φ)
            = R₂.map (e₁.homEquiv.symm x.val).op
                (φ.app (Opposite.op A) (e₁.homEquiv (𝟙 A))) := by
              rw [e₂.homEquiv_comp, hΦ]
          _ = φ.app (Opposite.op _) x.val := by
              rw [← NatTrans.naturality_apply]
              congr 1
              have hf : e₁.homEquiv (e₁.homEquiv.symm x.val) =
                  R₁.map (e₁.homEquiv.symm x.val).op (e₁.homEquiv (𝟙 A)) := by
                conv_lhs => rw [← Category.comp_id (e₁.homEquiv.symm x.val)]
                exact e₁.homEquiv_comp _ _
              rw [Equiv.apply_symm_apply] at hf
              exact hf.symm
          _ = σ _ := x.property
          _ = e₂.homEquiv (Limits.terminal.from _ ≫ sig) := by
              rw [e₂.homEquiv_comp, hsig]
              exact (hσ (Limits.terminal.from _)).symm
          _ = e₂.homEquiv (e₁.homEquiv.symm x.val ≫ sigTerm) := by
              congr 1
              rw [hsigTerm, ← Category.assoc]
              congr 1
              exact Limits.terminal.hom_ext _ _),
      left_inv := fun t => by
        apply equalizer.hom_ext
        rw [equalizer.lift_ι, Equiv.symm_apply_apply],
      right_inv := fun x => by
        apply Subtype.ext
        simp only [equalizer.lift_ι, Equiv.apply_symm_apply] },
    homEquiv_comp := by
      intro T U f g
      apply Subtype.ext
      show e₁.homEquiv ((f ≫ g) ≫ equalizer.ι Φ sigTerm) =
        R₁.map f.op (e₁.homEquiv (g ≫ equalizer.ι Φ sigTerm))
      rw [Category.assoc]
      exact e₁.homEquiv_comp f (g ≫ equalizer.ι Φ sigTerm) }⟩⟩
  · have hw : (equalizer.ι Φ sigTerm).left ≫ A.hom = (equalizer Φ sigTerm).hom := Over.w _
    have hι_ci : IsClosedImmersion (equalizer.ι Φ sigTerm).left := inferInstance
    rw [← hw]
    infer_instance
  · have hw : (equalizer.ι Φ sigTerm).left ≫ A.hom = (equalizer Φ sigTerm).hom := Over.w _
    have hι_ci : IsClosedImmersion (equalizer.ι Φ sigTerm).left := inferInstance
    rw [← hw]
    infer_instance

/-- The relative line-isomorphism functor of two invertible sheaves on a family of curves
is represented by a scheme affine and locally of finite type over the base. -/
private theorem relativeLineIsomorphismFunctor_representable_affine' (C S : Scheme.{0}) (π : C ⟶ S)
    [TauCeti.AlgebraicGeometry.FamilyOfCurves π]
    (L M : TauCeti.AlgebraicGeometry.InvertibleSheaf C) :
    ∃ P : Over S, IsAffineHom P.hom ∧ LocallyOfFiniteType P.hom ∧
      Nonempty ((relativeLineIsomorphismFunctor C S π L M).RepresentableBy P) := by
  obtain ⟨W₁, hW₁a, hW₁f, ⟨e₁⟩⟩ := presheafHom_representing_affine C S π L M
  obtain ⟨W₂, hW₂a, hW₂f, ⟨e₂⟩⟩ := presheafHom_representing_affine C S π M L
  obtain ⟨V₁, hV₁a, hV₁f, ⟨e₃⟩⟩ := presheafHom_representing_affine C S π L L
  obtain ⟨V₂, hV₂a, hV₂f, ⟨e₄⟩⟩ := presheafHom_representing_affine C S π M M
  haveI := hW₁a; haveI := hW₂a; haveI := hV₁a; haveI := hV₂a
  haveI hW₁t : LocallyOfFiniteType W₁.hom := inferInstance
  haveI hW₂t : LocallyOfFiniteType W₂.hom := inferInstance
  haveI hV₁t : LocallyOfFiniteType V₁.hom := inferInstance
  haveI hV₂t : LocallyOfFiniteType V₂.hom := inferInstance
  obtain ⟨hWProdA, hWProdF⟩ :=
    prod_hom_isAffineHom_locallyOfFiniteType W₁ W₂ hW₁a hW₂a hW₁t hW₂t
  obtain ⟨hVProdA, hVProdF⟩ :=
    prod_hom_isAffineHom_locallyOfFiniteType V₁ V₂ hV₁a hV₂a hV₁t hV₂t
  -- Conjugating a morphism of pullbacks by the pullback comparison isomorphisms preserves
  -- composition and identities (abstract module level).
  have conj_comp : ∀ {A B D : Scheme.{0}} (j : A ⟶ B) (p : B ⟶ D) (q : A ⟶ D)
      (hj : j ≫ p = q) {X Y Z : D.Modules}
      (a : (Scheme.Modules.pullback p).obj X ⟶ (Scheme.Modules.pullback p).obj Y)
      (b : (Scheme.Modules.pullback p).obj Y ⟶ (Scheme.Modules.pullback p).obj Z),
      (Scheme.Modules.pullbackCongr hj).inv.app X ≫
          (Scheme.Modules.pullbackComp j p).inv.app X ≫
          (Scheme.Modules.pullback j).map (a ≫ b) ≫
          (Scheme.Modules.pullbackComp j p).hom.app Z ≫
          (Scheme.Modules.pullbackCongr hj).hom.app Z =
        ((Scheme.Modules.pullbackCongr hj).inv.app X ≫
          (Scheme.Modules.pullbackComp j p).inv.app X ≫
          (Scheme.Modules.pullback j).map a ≫
          (Scheme.Modules.pullbackComp j p).hom.app Y ≫
          (Scheme.Modules.pullbackCongr hj).hom.app Y) ≫
        ((Scheme.Modules.pullbackCongr hj).inv.app Y ≫
          (Scheme.Modules.pullbackComp j p).inv.app Y ≫
          (Scheme.Modules.pullback j).map b ≫
          (Scheme.Modules.pullbackComp j p).hom.app Z ≫
          (Scheme.Modules.pullbackCongr hj).hom.app Z) := by
    intro A B D j p q hj X Y Z a b
    simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_app_assoc]
  have conj_id : ∀ {A B D : Scheme.{0}} (j : A ⟶ B) (p : B ⟶ D) (q : A ⟶ D)
      (hj : j ≫ p = q) (X : D.Modules),
      (Scheme.Modules.pullbackCongr hj).inv.app X ≫
          (Scheme.Modules.pullbackComp j p).inv.app X ≫
          (Scheme.Modules.pullback j).map (𝟙 ((Scheme.Modules.pullback p).obj X)) ≫
          (Scheme.Modules.pullbackComp j p).hom.app X ≫
          (Scheme.Modules.pullbackCongr hj).hom.app X = 𝟙 _ := by
    intro A B D j p q hj X
    rw [CategoryTheory.Functor.map_id]
    erw [Category.id_comp]
    rw [Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app]
  -- A natural transformation between products of presheaves built from fibrewise operations.
  let pairφ : ∀ (A B E F : (Over S)ᵒᵖ ⥤ Type 0)
      (c₁ : ∀ T, A.obj T → B.obj T → E.obj T) (c₂ : ∀ T, A.obj T → B.obj T → F.obj T),
      (∀ {T U} (f : T ⟶ U) a b, c₁ U (A.map f a) (B.map f b) = E.map f (c₁ T a b)) →
      (∀ {T U} (f : T ⟶ U) a b, c₂ U (A.map f a) (B.map f b) = F.map f (c₂ T a b)) →
      (FunctorToTypes.prod A B ⟶ FunctorToTypes.prod E F) :=
    fun A B E F c₁ c₂ h₁ h₂ =>
      { app := fun T => TypeCat.ofHom (fun p => (c₁ T p.1 p.2, c₂ T p.1 p.2))
        naturality := fun T U f => by
          ext p
          · exact h₁ f p.1 p.2
          · exact h₂ f p.1 p.2 }
  -- A product of representable presheaves is representable.
  have prodRep : ∀ {F G : (Over S)ᵒᵖ ⥤ Type 0} {Z₁ Z₂ : Over S}
      (eF : F.RepresentableBy Z₁) (eG : G.RepresentableBy Z₂),
      (FunctorToTypes.prod F G).RepresentableBy (Z₁ ⨯ Z₂) := by
    intro F G Z₁ Z₂ eF eG
    let prodEquiv : ∀ {T : Over S}, (T ⟶ Z₁ ⨯ Z₂) ≃ (T ⟶ Z₁) × (T ⟶ Z₂) := fun {T} =>
      { toFun := fun t => (t ≫ Limits.prod.fst, t ≫ Limits.prod.snd)
        invFun := fun p => Limits.prod.lift p.1 p.2
        left_inv := fun t => Limits.prod.hom_ext (Limits.prod.lift_fst _ _)
          (Limits.prod.lift_snd _ _)
        right_inv := fun p => Prod.ext (Limits.prod.lift_fst _ _) (Limits.prod.lift_snd _ _) }
    exact { homEquiv := prodEquiv.trans (Equiv.prodCongr eF.homEquiv eG.homEquiv)
            homEquiv_comp := by
              intro T U f g
              apply Prod.ext
              · show eF.homEquiv ((f ≫ g) ≫ Limits.prod.fst) =
                  F.map f.op (eF.homEquiv (g ≫ Limits.prod.fst))
                rw [Category.assoc]
                exact eF.homEquiv_comp f _
              · show eG.homEquiv ((f ≫ g) ≫ Limits.prod.snd) =
                  G.map f.op (eG.homEquiv (g ≫ Limits.prod.snd))
                rw [Category.assoc]
                exact eG.homEquiv_comp f _ }
  -- Base change `Over S ⥤ Over C` with objects the projections `C ×_S T ⟶ C` of the fibre.
  let sw : ∀ T : Over S, Over.mk (Limits.pullback.fst π T.hom) ≅ (Over.pullback π).obj T :=
    fun T => Over.isoMk (Limits.pullbackSymmetry π T.hom) (by
      simp)
  let bc : Over S ⥤ Over C := (Over.pullback π).copyObj
    (fun T => Over.mk (Limits.pullback.fst π T.hom)) (fun T => (sw T).symm)
  let jm : ∀ {T U : Over S} (g : U ⟶ T), Limits.pullback π U.hom ⟶ Limits.pullback π T.hom :=
    fun {T U} g => Limits.pullback.map π U.hom π T.hom (𝟙 C) g.left (𝟙 S) (by simp)
      (by simp [g.w])
  have hjm : ∀ {T U : Over S} (g : U ⟶ T),
      jm g ≫ Limits.pullback.fst π T.hom = Limits.pullback.fst π U.hom := fun g => by
    simp [jm, Limits.pullback.map]
  have bc_map_left : ∀ {T U : Over S} (g : U ⟶ T), (bc.map g).left = jm g := by
    intro T U g
    have hleft : (bc.map g).left =
        (Limits.pullbackSymmetry π U.hom).hom ≫
          ((Over.pullback π).map g).left ≫ (Limits.pullbackSymmetry π T.hom).inv := rfl
    rw [hleft]
    apply Limits.pullback.hom_ext <;>
      simp [jm, Category.assoc, Limits.pullbackSymmetry_inv_comp_fst,
        Limits.pullbackSymmetry_inv_comp_snd, Limits.pullbackSymmetry_hom_comp_snd,
        Over.pullback_map_left]
  -- Transport representability of the Hom presheaves to `bc`.
  have transport : ∀ (X Y : C.Modules) {W : Over S},
      ((Over.pullback π).op ⋙
        TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor.presheafHom X Y).RepresentableBy W →
      (bc.op ⋙
        TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor.presheafHom X Y).RepresentableBy W :=
    fun X Y _ e => e.ofIso (Functor.isoWhiskerRight
      (NatIso.op ((Over.pullback π).isoCopyObj
        (fun T => Over.mk (Limits.pullback.fst π T.hom)) (fun T => (sw T).symm))).symm
      (TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor.presheafHom X Y))
  -- The restriction maps of the Hom presheaves are conjugation by the pullback comparisons.
  have key : ∀ {T U : Over S} (g : U ⟶ T) (X Y : C.Modules)
      (a : (Scheme.Modules.pullback (Limits.pullback.fst π T.hom)).obj X ⟶
        (Scheme.Modules.pullback (Limits.pullback.fst π T.hom)).obj Y),
      ((bc.op ⋙ TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor.presheafHom
        X Y).map g.op) a =
      (Scheme.Modules.pullbackCongr (hjm g)).inv.app X ≫
        (Scheme.Modules.pullbackComp (jm g) (Limits.pullback.fst π T.hom)).inv.app X ≫
        (Scheme.Modules.pullback (jm g)).map a ≫
        (Scheme.Modules.pullbackComp (jm g) (Limits.pullback.fst π T.hom)).hom.app Y ≫
        (Scheme.Modules.pullbackCongr (hjm g)).hom.app Y := by
    have gen : ∀ {T U : Over S} (g : U ⟶ T) (X Y : C.Modules)
        (j : Limits.pullback π U.hom ⟶ Limits.pullback π T.hom)
        (hj : j ≫ Limits.pullback.fst π T.hom = Limits.pullback.fst π U.hom)
        (hjbc : (bc.map g).left = j)
        (a : (Scheme.Modules.pullback (Limits.pullback.fst π T.hom)).obj X ⟶
          (Scheme.Modules.pullback (Limits.pullback.fst π T.hom)).obj Y),
        ((bc.op ⋙ TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor.presheafHom
          X Y).map g.op) a =
        (Scheme.Modules.pullbackCongr hj).inv.app X ≫
          (Scheme.Modules.pullbackComp j (Limits.pullback.fst π T.hom)).inv.app X ≫
          (Scheme.Modules.pullback j).map a ≫
          (Scheme.Modules.pullbackComp j (Limits.pullback.fst π T.hom)).hom.app Y ≫
          (Scheme.Modules.pullbackCongr hj).hom.app Y := by
      intro T U g X Y j hj hjbc a
      subst hjbc
      simp only [Functor.comp_map, Functor.op_map]
      exact TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor_pullHom a _ _ _ _ _
    intro T U g X Y a
    exact gen g X Y (jm g) (hjm g) (bc_map_left g) a
  let H : C.Modules → C.Modules → (Over S)ᵒᵖ ⥤ Type 0 := fun X Y =>
    bc.op ⋙ TauCeti.AlgebraicGeometry.Descent.modulesPseudofunctor.presheafHom X Y
  -- Restriction preserves composition and identities.
  have key_comp : ∀ {T U : (Over S)ᵒᵖ} (f : T ⟶ U) (X Y Z : C.Modules)
      (a : (Scheme.Modules.pullback (Limits.pullback.fst π T.unop.hom)).obj X ⟶
        (Scheme.Modules.pullback (Limits.pullback.fst π T.unop.hom)).obj Y)
      (b : (Scheme.Modules.pullback (Limits.pullback.fst π T.unop.hom)).obj Y ⟶
        (Scheme.Modules.pullback (Limits.pullback.fst π T.unop.hom)).obj Z),
      (H X Z).map f (a ≫ b) =
        ((H X Y).map f a : (Scheme.Modules.pullback (Limits.pullback.fst π U.unop.hom)).obj X ⟶
          (Scheme.Modules.pullback (Limits.pullback.fst π U.unop.hom)).obj Y) ≫
        ((H Y Z).map f b : (Scheme.Modules.pullback (Limits.pullback.fst π U.unop.hom)).obj Y ⟶
          (Scheme.Modules.pullback (Limits.pullback.fst π U.unop.hom)).obj Z) := by
    intro T U f X Y Z a b
    exact (key f.unop X Z (a ≫ b)).trans
      ((conj_comp (jm f.unop) _ _ (hjm f.unop) a b).trans
        (congrArg₂
          (fun (x : (Scheme.Modules.pullback (Limits.pullback.fst π U.unop.hom)).obj X ⟶
              (Scheme.Modules.pullback (Limits.pullback.fst π U.unop.hom)).obj Y)
            (y : (Scheme.Modules.pullback (Limits.pullback.fst π U.unop.hom)).obj Y ⟶
              (Scheme.Modules.pullback (Limits.pullback.fst π U.unop.hom)).obj Z) => x ≫ y)
          (key f.unop X Y a).symm (key f.unop Y Z b).symm))
  have key_id : ∀ {T U : (Over S)ᵒᵖ} (f : T ⟶ U) (X : C.Modules),
      (H X X).map f (𝟙 ((Scheme.Modules.pullback (Limits.pullback.fst π T.unop.hom)).obj X)) =
        𝟙 ((Scheme.Modules.pullback (Limits.pullback.fst π U.unop.hom)).obj X) :=
    fun f X => (key f.unop X X _).trans (conj_id (jm f.unop) _ _ (hjm f.unop) X)
  -- The composition map `(a, b) ↦ (a ≫ b, b ≫ a)` and the identity section.
  let φ := pairφ (H L.obj M.obj) (H M.obj L.obj) (H L.obj L.obj) (H M.obj M.obj)
    (fun _ a b => a ≫ b) (fun _ a b => b ≫ a)
    (fun f a b => (key_comp f _ _ _ a b).symm) (fun f a b => (key_comp f _ _ _ b a).symm)
  let σ : ∀ T : Over S, (FunctorToTypes.prod (H L.obj L.obj) (H M.obj M.obj)).obj (Opposite.op T) :=
    fun T => (𝟙 ((Scheme.Modules.pullback (Limits.pullback.fst π T.hom)).obj L.obj),
      𝟙 ((Scheme.Modules.pullback (Limits.pullback.fst π T.hom)).obj M.obj))
  have hσ : ∀ {T U : Over S} (g : U ⟶ T),
      (FunctorToTypes.prod (H L.obj L.obj) (H M.obj M.obj)).map g.op (σ T) = σ U :=
    fun g => Prod.ext (key_id g.op L.obj) (key_id g.op M.obj)
  obtain ⟨P, hPaff, hPlft, ⟨eP⟩⟩ := sectionEqualizerRepresentableBy_affine'
    (prodRep (transport L.obj M.obj e₁) (transport M.obj L.obj e₂))
    (prodRep (transport L.obj L.obj e₃) (transport M.obj M.obj e₄)) φ σ hσ hWProdA hWProdF hVProdA
  -- Reindexing an isomorphism is conjugation of its forward map.
  have keyIso : ∀ {T U : Over S} (g : U ⟶ T) (e : relativeLineIsomorphismFiber C S π L M T),
      Iso.hom (relativeLineIsomorphismReindex C S π L M g e) =
        (Scheme.Modules.pullbackCongr (hjm g)).inv.app L.obj ≫
          (Scheme.Modules.pullbackComp (jm g) (Limits.pullback.fst π T.hom)).inv.app L.obj ≫
          (Scheme.Modules.pullback (jm g)).map (Iso.hom e) ≫
          (Scheme.Modules.pullbackComp (jm g) (Limits.pullback.fst π T.hom)).hom.app M.obj ≫
          (Scheme.Modules.pullbackCongr (hjm g)).hom.app M.obj := by
    intro T U g e
    have h : Iso.hom (relativeLineIsomorphismReindex C S π L M g e) =
        ((Scheme.Modules.pullbackComp (jm g) (Limits.pullback.fst π T.hom)).app L.obj ≪≫
            (Scheme.Modules.pullbackCongr (hjm g)).app L.obj).inv ≫
          ((Scheme.Modules.pullback (jm g)).map (Iso.hom e) ≫
            ((Scheme.Modules.pullbackComp (jm g) (Limits.pullback.fst π T.hom)).app M.obj ≪≫
              (Scheme.Modules.pullbackCongr (hjm g)).app M.obj).hom) := rfl
    rw [h]
    simp only [Iso.trans_inv, Iso.trans_hom, Iso.app_inv, Iso.app_hom, Category.assoc]
  -- The section equalizer is the isomorphism functor: pairs of mutually inverse maps.
  have isoEq : Stacks.AlgebraicGeometry.Space.sectionEqualizerFunctor
      (FunctorToTypes.prod (H L.obj M.obj) (H M.obj L.obj))
      (FunctorToTypes.prod (H L.obj L.obj) (H M.obj M.obj)) φ (fun T => σ T.unop)
      (fun {T T'} f => hσ f.unop) ≅ relativeLineIsomorphismFunctor C S π L M :=
    NatIso.ofComponents (fun T => Equiv.toIso {
      toFun := fun x => Iso.mk x.val.1 x.val.2 (congrArg Prod.fst x.property)
        (congrArg Prod.snd x.property)
      invFun := fun e => ⟨(Iso.hom e, Iso.inv e), Prod.ext (Iso.hom_inv_id e) (Iso.inv_hom_id e)⟩
      left_inv := fun x => Subtype.ext (Prod.ext rfl rfl)
      right_inv := fun e => Iso.ext rfl }) (by
      intro T U f
      ext x
      apply Iso.ext
      exact (key f.unop L.obj M.obj x.val.1).trans
        (keyIso f.unop (Iso.mk x.val.1 x.val.2 (congrArg Prod.fst x.property)
          (congrArg Prod.snd x.property) : relativeLineIsomorphismFiber C S π L M T.unop)).symm)
  exact ⟨P, hPaff, hPlft, ⟨eP.ofIso isoEq⟩⟩

/-- Any scheme representing the relative line-isomorphism functor of two invertible
sheaves on a family of curves is affine and locally of finite type over the base. -/
theorem relativeLineIsomorphism_isAffineHom_locallyOfFiniteType {C S : Scheme.{0}}
    (π : C ⟶ S) [FamilyOfCurves π] (L M : InvertibleSheaf C) (P : Over S)
    (hP : (relativeLineIsomorphismFunctor C S π L M).RepresentableBy P) :
    _root_.AlgebraicGeometry.IsAffineHom P.hom ∧ LocallyOfFiniteType P.hom := by
  obtain ⟨P', hP'a, hP'f, ⟨eP'⟩⟩ := relativeLineIsomorphismFunctor_representable_affine' C S π L M
  have e : P ≅ P' := hP.uniqueUpToIso eP'
  have hπ : P.hom = e.hom.left ≫ P'.hom := (Over.w e.hom).symm
  have hi : IsIso e.hom.left := by
    refine ⟨e.inv.left, ?_, ?_⟩
    · have h1 := congrArg Over.Hom.left e.hom_inv_id
      rw [Over.comp_left, Over.id_left] at h1
      exact h1
    · have h2 := congrArg Over.Hom.left e.inv_hom_id
      rw [Over.comp_left, Over.id_left] at h2
      exact h2
  haveI := hP'a
  haveI := hP'f
  haveI := hi
  rw [hπ]
  exact ⟨inferInstance, inferInstance⟩

end HodgeAtoms.Stack
