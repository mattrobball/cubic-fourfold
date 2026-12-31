module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.sections_from_frame
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_etale_local_frame.atlas_open_charts_coversTop
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.section_pair_cover_refinement_of_cover
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_objects_cover
import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtaleSection.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object_sections
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object.api

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open scoped Pseudofunctor.StrongTrans

attribute [local instance] CategoryTheory.uliftCategory

/-- On a scheme chart `U` (identified with a scheme `D`), a compatible section of the pulled-back
module that comes from a frame chart `V` lies in the span of the pulled-back frame sections:
expand at the identity element of `D` in the pulled-back frame basis and transport the expansion
to every scheme point by compatibility. -/
private theorem stackFiniteLocallyFree_etalePullbackSection_span_schemeChart
    {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (F : StackFiniteLocallyFreeModule X)
    (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (ρ : ℕ)
    (s : Fin ρ → ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V))
    (hs : ∀ (j : V.V.obj.Elements) (x : X.toSchPseudofunctor.CoGrothendieck)
        (φ : x ⟶ etaleElemToCoGroth V j),
      ∃ b : Module.Basis (Fin ρ)
          ((TauCeti.SheafOfModules.ringCatSheaf
            (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj.obj (op x))
          (F.carrier.val.obj (op x)),
        ∀ k, b k = (F.carrier.val.map φ.op).hom ((s k).1 j))
    (U : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (D : Scheme.{u})
    (e : U.V ≅ TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj D)
    (p : ((sectionPairFunctor g hX hX').obj V).obj.obj (op U))
    (t : ModuleCat.sectionsSubmodule
      (etaleSectionsFunctor (stackFiniteLocallyFree_pullback g F).carrier U)) :
    t ∈ Submodule.span (globalFunctions U.V.obj)
      {b | ∃ (V' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
            (s' : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V'))
            (p' : ((sectionPairFunctor g hX hX').obj V').obj.obj (op U)),
          b = stackFiniteLocallyFree_etalePullbackSection g hX hX' F V' s' U p'} := by
  classical
  have hobj : (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj D).obj =
      yoneda.obj D :=
    TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme_obj_obj D
  let epre : U.V.obj ≅ (TauCeti.AlgebraicGeometry.Spaces.AlgSpace.ofScheme.obj D).obj :=
    { hom := e.hom.hom
      inv := e.inv.hom
      hom_inv_id := congrArg InducedCategory.Hom.hom e.hom_inv_id
      inv_hom_id := congrArg InducedCategory.Hom.hom e.inv_hom_id }
  let e' : U.V.obj ≅ yoneda.obj D := epre ≪≫ eqToIso hobj
  let E : globalFunctions U.V.obj ≃+* Γ(D, ⊤) := globalFunctionsEquivOfIso e'
  let jid : U.V.obj.Elements := U.V.obj.elementsMk (op D) (e'.inv.app (op D) (𝟙 D))
  let a : ∀ j : U.V.obj.Elements,
      (Pseudofunctor.CoGrothendieck.map g).obj (etaleElemToCoGroth U j) ⟶
        etaleElemToCoGroth V ((NatTrans.mapElements p.1.hom).obj j) :=
    fun j => { base := 𝟙 j.1.unop
               fiber := (p.2.inv.as.app ⟨j.1⟩).toNatTrans.app (ULift.up (Discrete.mk j.2)) ≫
        (X.toSchPseudofunctor.mapId ⟨j.1⟩).inv.toNatTrans.app _ }
  have hbasic : ∀ (k : Fin ρ) (j : U.V.obj.Elements),
      (stackFiniteLocallyFree_etalePullbackSection g hX hX' F V (s k) U p).1 j =
        F.carrier.val.presheaf.map (a j).op
          ((s k).1 ((NatTrans.mapElements p.1.hom).obj j)) :=
    fun k j => stackFiniteLocallyFree_etalePullbackSection_apply g hX hX' F V (s k) U p j
  obtain ⟨b, hb⟩ := hs ((NatTrans.mapElements p.1.hom).obj jid)
    ((Pseudofunctor.CoGrothendieck.map g).obj (etaleElemToCoGroth U jid)) (a jid)
  let c : Fin ρ → Γ(D, ⊤) := fun k => b.repr (t.1 jid) k
  let coeff : Fin ρ → globalFunctions U.V.obj := fun k => E.symm (c k)
  have hcoeff_id : ∀ k, (coeff k).1 jid = c k := by
    intro k
    have h1 : E (coeff k) = c k := E.apply_symm_apply _
    rw [globalFunctionsEquivOfIso_apply, representedGlobalSectionsEvaluation_apply,
      globalFunctionsMap_apply_val] at h1
    exact h1
  -- For each scheme point `j` of `U`, the scheme morphism `π j : j.1.unop ⟶ D` and the
  -- corresponding arrow `jid ⟶ j` in the category of elements.
  let π : ∀ j : U.V.obj.Elements, j.1.unop ⟶ D :=
    fun j => e'.hom.app (op j.1.unop) j.2
  let u : ∀ j : U.V.obj.Elements, jid ⟶ j :=
    fun j => ⟨(π j).op, by
      show U.V.obj.map (π j).op (e'.inv.app (op D) (𝟙 D)) = j.2
      rw [← NatTrans.naturality_apply e'.inv (π j).op (𝟙 D)]
      have hyon : (yoneda.obj D).map (π j).op (𝟙 D) = π j := by simp
      rw [hyon]
      show e'.inv.app (op j.1.unop) (e'.hom.app (op j.1.unop) j.2) = j.2
      exact congrArg (fun φ : U.V.obj ⟶ U.V.obj => (φ.app (op j.1.unop)) j.2)
        e'.hom_inv_id⟩
  have heval : ∀ (k : Fin ρ) (j : U.V.obj.Elements),
      etaleGlobalEval U j (coeff k) = (Scheme.Γ.map (π j).op).hom (c k) := by
    intro k j
    have hcompat : ((Functor.Elements.π U.V.obj ⋙ Scheme.Γ ⋙
        forget₂ CommRingCat RingCat).map (u j)) ((coeff k).1 jid) = (coeff k).1 j :=
      (coeff k).2 (u j)
    show (coeff k).1 j = (Scheme.Γ.map (π j).op).hom (c k)
    rw [← hcoeff_id k, ← hcompat]
    rfl
  have key : ∀ j : U.V.obj.Elements, t.1 j =
      ∑ k, (coeff k) •
        (stackFiniteLocallyFree_etalePullbackSection g hX hX' F V (s k) U p).1 j := by
    intro j
    letI : Module Γ(j.1.unop, ⊤)
        (F.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map g).obj
          (etaleElemToCoGroth U j)))) :=
      inferInstanceAs (Module ((TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj.obj
        (op ((Pseudofunctor.CoGrothendieck.map g).obj (etaleElemToCoGroth U j)))) _)
    letI : Module Γ(D, ⊤)
        (F.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map g).obj
          (etaleElemToCoGroth U jid)))) :=
      inferInstanceAs (Module ((TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj.obj
        (op ((Pseudofunctor.CoGrothendieck.map g).obj (etaleElemToCoGroth U jid)))) _)
    letI : Module Γ(j.1.unop, ⊤)
        ((etaleSectionsFunctor (stackFiniteLocallyFree_pullback g F).carrier U).obj j) :=
      inferInstanceAs (Module Γ(j.1.unop, ⊤)
        (F.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map g).obj
          (etaleElemToCoGroth U j)))))
    letI : Module ((TauCeti.SheafOfModules.ringCatSheaf
        (StackBigFlatSite.structureSheaf X'.toSchPseudofunctor X'.isGroupoid)).obj.obj
        (op (etaleElemToCoGroth U j)))
        ((etaleSectionsFunctor (stackFiniteLocallyFree_pullback g F).carrier U).obj j) :=
      inferInstanceAs (Module Γ(j.1.unop, ⊤)
        ((etaleSectionsFunctor (stackFiniteLocallyFree_pullback g F).carrier U).obj j))
    have htj : t.1 j = F.carrier.val.map
        ((Pseudofunctor.CoGrothendieck.map g).map (etaleElemHomToCoGroth U (u j))).op
        (t.1 jid) := by
      have h := t.2 (u j)
      exact h.symm
    have hbj : ∀ k : Fin ρ, F.carrier.val.map
        ((Pseudofunctor.CoGrothendieck.map g).map (etaleElemHomToCoGroth U (u j))).op (b k) =
        (stackFiniteLocallyFree_etalePullbackSection g hX hX' F V (s k) U p).1 j := by
      intro k
      rw [hb k]
      show F.carrier.val.presheaf.map
          ((Pseudofunctor.CoGrothendieck.map g).map (etaleElemHomToCoGroth U (u j))).op
          (F.carrier.val.presheaf.map (a jid).op
            ((s k).1 ((NatTrans.mapElements p.1.hom).obj jid))) =
        (stackFiniteLocallyFree_etalePullbackSection g hX hX' F V (s k) U p).1 j
      rw [← hbasic k jid]
      have h := (stackFiniteLocallyFree_etalePullbackSection g hX hX' F V (s k) U p).2 (u j)
      exact h
    have stepA : t.1 j = ((F.carrier.val.map
          ((Pseudofunctor.CoGrothendieck.map g).map (etaleElemHomToCoGroth U (u j))).op
          (∑ k, (c k) • b k)) :
        (etaleSectionsFunctor (stackFiniteLocallyFree_pullback g F).carrier U).obj j) :=
      htj.trans (congrArg _ (Module.Basis.sum_repr b (t.1 jid)).symm)
    have stepB : ((F.carrier.val.map
          ((Pseudofunctor.CoGrothendieck.map g).map (etaleElemHomToCoGroth U (u j))).op
          (∑ k, (c k) • b k)) :
        (etaleSectionsFunctor (stackFiniteLocallyFree_pullback g F).carrier U).obj j) =
        ∑ k, (coeff k) •
          (stackFiniteLocallyFree_etalePullbackSection g hX hX' F V (s k) U p).1 j := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      have hsmul2 : (F.carrier.val.map
            ((Pseudofunctor.CoGrothendieck.map g).map (etaleElemHomToCoGroth U (u j))).op)
            ((c k) • b k) =
          (etaleGlobalEval U j (coeff k)) •
            ((stackFiniteLocallyFree_etalePullbackSection g hX hX' F V (s k) U p).1 j :
              F.carrier.val.obj (op ((Pseudofunctor.CoGrothendieck.map g).obj
                (etaleElemToCoGroth U j)))) := by
        rw [heval k j, ← hbj k]
        exact map_smulₛₗ
          (F.carrier.val.map
            ((Pseudofunctor.CoGrothendieck.map g).map
              (etaleElemHomToCoGroth U (u j))).op).hom (c k) (b k)
      exact hsmul2
    exact stepA.trans stepB
  have ht_eq : t = ∑ k, (coeff k) •
      stackFiniteLocallyFree_etalePullbackSection g hX hX' F V (s k) U p := by
    apply Subtype.ext
    funext j
    rw [key j]
    have hsum : ((∑ k, (coeff k) •
        stackFiniteLocallyFree_etalePullbackSection g hX hX' F V (s k) U p).1) j =
        ∑ k, (coeff k) •
          (stackFiniteLocallyFree_etalePullbackSection g hX hX' F V (s k) U p).1 j := by
      simp only [Submodule.coe_sum, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro k _
      rfl
    rw [hsum]
  rw [ht_eq]
  apply Submodule.sum_mem
  intro k _
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨V, s k, p, rfl⟩)

/-- Compatible sections of the Cartesian pullback are locally in the target
module span of the restricted compatible sections from the base. -/
@[blueprint "etale_section_locally_etalePullbackSection"]
theorem stackFiniteLocallyFree_etaleSection_locally_etalePullbackSpan
    {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (F : StackFiniteLocallyFreeModule X) :
    let R := structurePresheaf X'.toSchPseudofunctor ⋙ forget₂ CommRingCat RingCat
    let M := stackFiniteLocallyFree_etalePresheaf (stackFiniteLocallyFree_pullback g F).carrier
    ∀ (W : (AlgebraicSpaceEtaleObject X'.toSchPseudofunctor)ᵒᵖ) (t : M.obj W),
      ∃ S ∈ etaleTopology X'.toSchPseudofunctor W.unop,
        ∀ {W' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor} (f : W' ⟶ W.unop)
          (_ : S.arrows f),
          let basic : Set (M.obj (op W')) :=
            { b | ∃ (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
                  (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V))
                  (p : ((sectionPairFunctor g hX hX').obj V).obj.obj (op W')),
                b = stackFiniteLocallyFree_etalePullbackSection g hX hX' F V s W' p }
          M.map f.op t ∈ Submodule.span (R.obj (op W')) basic := by
  intro R M W t
  classical
  -- Restriction of a concrete pulled-back section along an arrow of `X'_et`.
  have hrestrict : ∀ {W₁ W₂ : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor}
      (h : W₂ ⟶ W₁) (V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
      (s : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V))
      (q : ((sectionPairFunctor g hX hX').obj V).obj.obj (op W₁)),
      (stackFiniteLocallyFree_etalePresheaf
          (stackFiniteLocallyFree_pullback g F).carrier).map h.op
        (stackFiniteLocallyFree_etalePullbackSection g hX hX' F V s W₁ q) =
      stackFiniteLocallyFree_etalePullbackSection g hX hX' F V s W₂
        (((sectionPairFunctor g hX hX').obj V).obj.map h.op q) := by
    intro W₁ W₂ h V s q
    apply (stackFiniteLocallyFree_toEtaleSection_bijective _ (op W₂)).1
    rw [stackFiniteLocallyFree_toEtaleSection_naturality]
    have hDir := ConcreteCategory.congr_hom
      (stackFiniteLocallyFree_etalePullbackDirImg_naturality g hX hX' F V s h.op) q
    exact hDir.symm
  -- Frame cover of `X` from an étale atlas and a trivializing open cover, rank varying by chart.
  obtain ⟨U₀, p₀, hEt₀, hSurj₀⟩ := hX.exists_etale_atlas
  obtain ⟨𝒱, h𝒱⟩ := (Scheme.Modules.isFiniteLocallyFree_iff_exists_openCover
    (F.pullback (schemePointObject p₀)).obj).mp
    (F.pullback (schemePointObject p₀)).property
  have hframe : ∀ j : 𝒱.I₀, ∃ (ρ : ℕ)
      (s : Fin ρ → ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier
        (atlasOpenChart U₀ p₀ hEt₀ (𝒱.X j) (𝒱.f j) (𝒱.map_prop j)))),
      ∀ (j' : (atlasOpenChart U₀ p₀ hEt₀ (𝒱.X j) (𝒱.f j) (𝒱.map_prop j)).V.obj.Elements)
        (x : X.toSchPseudofunctor.CoGrothendieck)
        (φ : x ⟶ etaleElemToCoGroth
          (atlasOpenChart U₀ p₀ hEt₀ (𝒱.X j) (𝒱.f j) (𝒱.map_prop j)) j'),
        ∃ b : Module.Basis (Fin ρ)
            ((TauCeti.SheafOfModules.ringCatSheaf
              (StackBigFlatSite.structureSheaf X.toSchPseudofunctor X.isGroupoid)).obj.obj (op x))
            (F.carrier.val.obj (op x)),
          ∀ k, b k = (F.carrier.val.map φ.op).hom ((s k).1 j') := by
    intro j
    obtain ⟨I, hI, ⟨e⟩⟩ := h𝒱 j
    have hFI : Finite I := hI
    haveI : Fintype I := Fintype.ofFinite I
    let e' : ((FiniteLocallyFreeSheaf.pullback (𝒱.f j)).obj
        (F.pullback (schemePointObject p₀))).obj ≅
        (FiniteLocallyFreeSheaf.free (𝒱.X j) I).obj :=
      eqToIso (FiniteLocallyFreeSheaf.pullback_obj_obj _ _) ≪≫ e ≪≫
        (eqToIso (FiniteLocallyFreeSheaf.free_obj _ _)).symm
    exact ⟨Nat.card I, sections_from_frame F (Nat.card I) U₀ p₀ hEt₀ (𝒱.X j) (𝒱.f j)
      (𝒱.map_prop j) I hFI ((Fintype.equivFin I).trans
        (Equiv.cast (congrArg Fin (Nat.card_eq_fintype_card).symm)))
      ⟨ObjectProperty.isoMk _ e'⟩⟩
  choose ρ s hs using hframe
  have hCovers : (etaleTopology X.toSchPseudofunctor).CoversTop
      (fun j : ULift.{u + 1} 𝒱.I₀ => atlasOpenChart U₀ p₀ hEt₀ (𝒱.X j.down)
        (𝒱.f j.down) (𝒱.map_prop j.down)) :=
    atlas_open_charts_coversTop hX U₀ p₀ hEt₀ hSurj₀ (ULift.{u + 1} 𝒱.I₀)
      (fun j => 𝒱.X j.down) (fun j => 𝒱.f j.down) (fun j => 𝒱.map_prop j.down)
      (fun t => by
        obtain ⟨j, w, hw⟩ := 𝒱.exists_eq t
        exact ⟨ULift.up j, w, hw⟩)
  have hCoversU : (etaleTopology X.toSchPseudofunctor).CoversTop
      (fun i : ULift.{u + 2} (ULift.{u + 1} 𝒱.I₀) =>
        atlasOpenChart U₀ p₀ hEt₀ (𝒱.X i.down.down) (𝒱.f i.down.down)
          (𝒱.map_prop i.down.down)) := by
    intro Z
    have h := hCovers Z
    convert h using 2
    ext Y f
    rw [Sieve.mem_ofObjects_iff, Sieve.mem_ofObjects_iff]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨i.down, hi⟩
    · rintro ⟨j, hj⟩
      exact ⟨ULift.up j, hj⟩
  obtain ⟨S₁, hS₁, hSP⟩ := sectionPairCoverRefinementOfCover g hX hX'
    (ULift.{u + 2} (ULift.{u + 1} 𝒱.I₀))
    (fun i => atlasOpenChart U₀ p₀ hEt₀ (𝒱.X i.down.down) (𝒱.f i.down.down)
      (𝒱.map_prop i.down.down))
    hCoversU W.unop
  refine ⟨Sieve.bind S₁.arrows
      (fun W' _ _ => Sieve.generate
        (fun (Z : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor) (_ : Z ⟶ W') =>
          IsAffineEtaleObject Z)),
    (etaleTopology X'.toSchPseudofunctor).bind_covering hS₁
      (fun W' _ _ => affineEtale_coversByProperty X'.toSchPseudofunctor W'), ?_⟩
  intro W'' f hf
  obtain ⟨W', f', f₁, hf₁, hf', rfl⟩ := hf
  obtain ⟨i, ⟨p₁⟩⟩ := hSP f₁ hf₁
  obtain ⟨Â, h2, hÂ, hÂaff, rfl⟩ := hf'
  obtain ⟨D, -, ⟨e⟩⟩ := (isAffineEtaleObject_iff Â).mp hÂaff
  have hspanÂ := stackFiniteLocallyFree_etalePullbackSection_span_schemeChart g hX hX' F
    (atlasOpenChart U₀ p₀ hEt₀ (𝒱.X i.down.down) (𝒱.f i.down.down)
      (𝒱.map_prop i.down.down)) (ρ i.down.down)
    (s i.down.down) (hs i.down.down) Â D e
    (((sectionPairFunctor g hX hX').obj
      (atlasOpenChart U₀ p₀ hEt₀ (𝒱.X i.down.down) (𝒱.f i.down.down)
        (𝒱.map_prop i.down.down))).obj.map hÂ.op p₁)
    (M.map hÂ.op (M.map f₁.op t))
  have hmap_eq : M.map ((h2 ≫ hÂ) ≫ f₁).op t =
      M.map h2.op (M.map hÂ.op (M.map f₁.op t)) :=
    (M.map_comp_apply f₁.op (hÂ.op ≫ h2.op) t).trans
      (M.map_comp_apply hÂ.op h2.op (M.map f₁.op t))
  have hmem : (M.map h2.op).hom (M.map hÂ.op (M.map f₁.op t)) ∈
      Submodule.span (R.obj (op W''))
        {b : M.obj (op W'') | ∃ (V' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
              (s' : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V'))
              (p' : ((sectionPairFunctor g hX hX').obj V').obj.obj (op W'')),
            b = stackFiniteLocallyFree_etalePullbackSection g hX hX' F V' s' W'' p'} := by
    refine Submodule.span_induction (p := fun
      (x : ModuleCat.sectionsSubmodule
        (etaleSectionsFunctor (stackFiniteLocallyFree_pullback g F).carrier Â)) _ =>
      (M.map h2.op).hom x ∈
      Submodule.span (R.obj (op W''))
        {b : M.obj (op W'') | ∃ (V' : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
              (s' : ModuleCat.sectionsSubmodule (etaleSectionsFunctor F.carrier V'))
              (p' : ((sectionPairFunctor g hX hX').obj V').obj.obj (op W'')),
            b = stackFiniteLocallyFree_etalePullbackSection g hX hX' F V' s' W'' p'})
      ?_ ?_ ?_ ?_ hspanÂ
    · intro x hx
      obtain ⟨V', s', p', rfl⟩ := hx
      show ((stackFiniteLocallyFree_etalePresheaf
        (stackFiniteLocallyFree_pullback g F).carrier).map h2.op) _ ∈ _
      rw [hrestrict h2 V' s' p']
      exact Submodule.subset_span ⟨V', s', _, rfl⟩
    · show ((stackFiniteLocallyFree_etalePresheaf
        (stackFiniteLocallyFree_pullback g F).carrier).map h2.op) 0 ∈ _
      rw [map_zero]
      exact Submodule.zero_mem _
    · intro x y _ _ ihx ihy
      have hadd : (M.map h2.op).hom (x + y) =
          (M.map h2.op).hom x + (M.map h2.op).hom y := map_add _ _ _
      rw [hadd]
      exact Submodule.add_mem _ ihx ihy
    · intro r x _ ih
      have hsmul : (M.map h2.op).hom (r • x) =
          ((structurePresheaf X'.toSchPseudofunctor ⋙
            forget₂ CommRingCat RingCat).map h2.op).hom r • (M.map h2.op).hom x :=
        (stackFiniteLocallyFree_etalePresheaf
          (stackFiniteLocallyFree_pullback g F).carrier).map_smul h2.op r x
      rw [hsmul]
      exact Submodule.smul_mem _ _ ih
  rw [hmap_eq]
  exact hmem

end HodgeAtoms.Stack
