module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import TauCeti.AlgebraicGeometry.Modules.Sections
public import TauCeti.AlgebraicGeometry.Limits.Coproduct
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.VectorBundle.OpenCover
public import StacksFrontier.AlgebraicGeometry.ClosedCoverGlue.Sections
public import StacksFrontier.AlgebraicGeometry.Etale.ElementaryNeighborhood.ProjectiveSectionsAlongFibre

public section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u v w

/-- Pulling an open of a summand of a coproduct back along the same summand recovers it. -/
theorem sigma_preimage_image {I : Type} (V : I → Scheme.{0}) (j : I)
    (W : (V j).Opens) : (Sigma.ι V j) ⁻¹ᵁ ((Sigma.ι V j) ''ᵁ W) = W := by
  haveI : IsOpenImmersion (Sigma.ι V j) := (sigmaOpenCover V).map_prop j
  ext x
  constructor
  · intro hx
    obtain ⟨w, hw, hww⟩ := hx
    have hwx : w = x := (Sigma.ι V j).isOpenEmbedding.isEmbedding.injective hww
    exact hwx ▸ hw
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- Pulling an open of one summand of a coproduct back along a different summand gives the
empty open. -/
theorem sigma_preimage_image_ne {I : Type} (V : I → Scheme.{0}) {i j : I}
    (hij : i ≠ j) (W : (V j).Opens) :
    (Sigma.ι V i) ⁻¹ᵁ ((Sigma.ι V j) ''ᵁ W) = ⊥ := by
  ext x
  constructor
  · intro hx
    obtain ⟨w, _, hw⟩ := hx
    exact absurd ((sigmaι_apply_mem_range_sigmaι_iff (X := V) x).mp ⟨w, hw⟩) hij
  · intro hx
    simp at hx

/-- A product over an index type whose only possibly non-zero factor is at `j` is isomorphic
to that factor. -/
noncomputable def productIsoOfUniqueSupport {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] {I : Type w} [DecidableEq I] (L : I → C) [HasProduct L] (j : I)
    (hzero : ∀ i, i ≠ j → IsZero (L i)) : (∏ᶜ L) ≅ L j := by
  let p : ∀ i, L j ⟶ L i :=
    fun i => if h : i = j then eqToHom (by subst h; rfl) else 0
  have hpj : p j = 𝟙 (L j) := by simp [p]
  have hpk : ∀ k (hk : k ≠ j), p k = 0 := by
    intro k hk
    simp [p, hk]
  let inv : L j ⟶ ∏ᶜ L := Limits.Pi.lift p
  have hinv : inv ≫ Limits.Pi.π L j = 𝟙 (L j) := by
    rw [Limits.Pi.lift_comp_π, hpj]
  have hhom : Limits.Pi.π L j ≫ inv = 𝟙 (∏ᶜ L) := by
    apply Limits.Pi.hom_ext
    intro k
    by_cases hk : k = j
    · subst hk
      rw [Category.assoc, Limits.Pi.lift_comp_π, hpj]
      simp
    · rw [Category.assoc, Limits.Pi.lift_comp_π, hpk k hk, Limits.comp_zero, Category.id_comp]
      exact ((hzero k hk).eq_zero_of_tgt (Limits.Pi.π L k)).symm
  exact ⟨Limits.Pi.π L j, inv, hhom, hinv⟩

/-- The product-on-a-single-support isomorphism is natural in maps whose only active component
is at the support index. -/
theorem productIsoOfUniqueSupport_map {C : Type u} [Category.{v} C]
    [HasZeroMorphisms C] {I : Type w} [DecidableEq I] {L L' : I → C}
    [HasProduct L] [HasProduct L'] (j : I)
    (hzero : ∀ i, i ≠ j → IsZero (L i))
    (hzero' : ∀ i, i ≠ j → IsZero (L' i)) (φ : ∀ i, L i ⟶ L' i) :
    Limits.Pi.map φ ≫ (productIsoOfUniqueSupport L' j hzero').hom =
      (productIsoOfUniqueSupport L j hzero).hom ≫ φ j := by
  change Limits.Pi.map φ ≫ Limits.Pi.π L' j = Limits.Pi.π L j ≫ φ j
  exact Limits.Pi.map_π φ j

/-- The product of the pushforwards of a family of modules along the summand inclusions of a
coproduct of schemes. -/
noncomputable abbrev sigmaModule {I : Type} (V : I → Scheme.{0})
    (N : ∀ i, (V i).Modules) : (∐ V).Modules :=
  ∏ᶜ fun i => (Scheme.Modules.pushforward (Sigma.ι V i)).obj (N i)

/-- The map of coproduct modules induced componentwise by a family of module maps. -/
noncomputable def sigmaModuleMap {I : Type} (V : I → Scheme.{0})
    {N N' : ∀ i, (V i).Modules} (φ : ∀ i, N i ⟶ N' i) :
    sigmaModule V N ⟶ sigmaModule V N' :=
  Limits.Pi.map (fun i => (Scheme.Modules.pushforward (Sigma.ι V i)).map (φ i))

/-- Restricting the coproduct module to the summand `j` recovers the factor at `j`. -/
noncomputable def sigmaModule_restrictIso {I : Type} (V : I → Scheme.{0})
    (N : ∀ i, (V i).Modules) (j : I) :
    (Scheme.Modules.restrictFunctor (Sigma.ι V j)).obj (sigmaModule V N) ≅ N j := by
  classical
  let ι : (i : I) → V i ⟶ (∐ V) := fun i => Sigma.ι V i
  let P : I → (∐ V).Modules := fun i =>
    (Scheme.Modules.pushforward (ι i)).obj (N i)
  let R := Scheme.Modules.restrictFunctor (ι j)
  haveI hLim : PreservesLimits R :=
    Stacks.StacksTag09NE.restrictFunctor_preservesLimits (ι j)
  let L : I → (V j).Modules := fun i => R.obj (P i)
  have hzero : ∀ i, i ≠ j → IsZero (L i) := by
    intro i hij
    rw [AlgebraicGeometry.Scheme.Modules.isZero_iff_subsingleton_sections]
    intro W
    show Subsingleton Γ(N i, (ι i) ⁻¹ᵁ ((ι j) ''ᵁ W))
    rw [sigma_preimage_image_ne V hij W]
    exact Stacks.AlgebraicGeometry.subsingleton_sections_bot (V i) (N i)
  let eProd : R.obj (sigmaModule V N) ≅ ∏ᶜ L := PreservesProduct.iso R P
  let eSingle : (∏ᶜ L) ≅ L j := productIsoOfUniqueSupport L j hzero
  exact eProd ≪≫ eSingle ≪≫
    (Scheme.Modules.restrictFunctorAdjCounitIso (ι j)).app (N j)

/-- The restriction comparisons `sigmaModule_restrictIso` are natural in the family of maps. -/
theorem sigmaModuleMap_restrictIso {I : Type} (V : I → Scheme.{0})
    {N N' : ∀ i, (V i).Modules} (φ : ∀ i, N i ⟶ N' i) (j : I) :
    (Scheme.Modules.restrictFunctor (Sigma.ι V j)).map (sigmaModuleMap V φ) ≫
        (sigmaModule_restrictIso V N' j).hom =
      (sigmaModule_restrictIso V N j).hom ≫ φ j := by
  classical
  let ι : (i : I) → V i ⟶ (∐ V) := fun i => Sigma.ι V i
  let P : I → (∐ V).Modules := fun i =>
    (Scheme.Modules.pushforward (ι i)).obj (N i)
  let P' : I → (∐ V).Modules := fun i =>
    (Scheme.Modules.pushforward (ι i)).obj (N' i)
  let Pmap : ∀ i, P i ⟶ P' i := fun i => (Scheme.Modules.pushforward (ι i)).map (φ i)
  let R := Scheme.Modules.restrictFunctor (ι j)
  haveI hLim : PreservesLimits R :=
    Stacks.StacksTag09NE.restrictFunctor_preservesLimits (ι j)
  let L : I → (V j).Modules := fun i => R.obj (P i)
  let L' : I → (V j).Modules := fun i => R.obj (P' i)
  have hzero : ∀ i, i ≠ j → IsZero (L i) := by
    intro i hij
    rw [AlgebraicGeometry.Scheme.Modules.isZero_iff_subsingleton_sections]
    intro W
    show Subsingleton Γ(N i, (ι i) ⁻¹ᵁ ((ι j) ''ᵁ W))
    rw [sigma_preimage_image_ne V hij W]
    exact Stacks.AlgebraicGeometry.subsingleton_sections_bot (V i) (N i)
  have hzero' : ∀ i, i ≠ j → IsZero (L' i) := by
    intro i hij
    rw [AlgebraicGeometry.Scheme.Modules.isZero_iff_subsingleton_sections]
    intro W
    show Subsingleton Γ(N' i, (ι i) ⁻¹ᵁ ((ι j) ''ᵁ W))
    rw [sigma_preimage_image_ne V hij W]
    exact Stacks.AlgebraicGeometry.subsingleton_sections_bot (V i) (N' i)
  let eP : R.obj (sigmaModule V N) ≅ ∏ᶜ L := PreservesProduct.iso R P
  let eP' : R.obj (sigmaModule V N') ≅ ∏ᶜ L' := PreservesProduct.iso R P'
  let eS : (∏ᶜ L) ≅ L j := productIsoOfUniqueSupport L j hzero
  let eS' : (∏ᶜ L') ≅ L' j := productIsoOfUniqueSupport L' j hzero'
  let cN : L j ≅ N j := (Scheme.Modules.restrictFunctorAdjCounitIso (ι j)).app (N j)
  let cN' : L' j ≅ N' j := (Scheme.Modules.restrictFunctorAdjCounitIso (ι j)).app (N' j)
  have hProd : R.map (sigmaModuleMap V φ) ≫ eP'.hom =
      eP.hom ≫ Limits.Pi.map (fun i => R.map (Pmap i)) := by
    simp only [eP, eP', PreservesProduct.iso_hom]
    apply Limits.Pi.hom_ext
    intro k
    calc
      (R.map (sigmaModuleMap V φ) ≫ piComparison R P') ≫ Limits.Pi.π L' k
          = R.map (sigmaModuleMap V φ) ≫ R.map (Limits.Pi.π P' k) := by
            rw [Category.assoc, piComparison_comp_π]
      _ = R.map (Limits.Pi.map Pmap ≫ Limits.Pi.π P' k) := by
            rw [show sigmaModuleMap V φ = Limits.Pi.map Pmap from rfl, ← Functor.map_comp]
      _ = R.map (Limits.Pi.π P k ≫ Pmap k) := by rw [Limits.Pi.map_π]
      _ = R.map (Limits.Pi.π P k) ≫ R.map (Pmap k) := by rw [Functor.map_comp]
      _ = piComparison R P ≫ Limits.Pi.π L k ≫ R.map (Pmap k) := by
            simp only [L]
            rw [← piComparison_comp_π (G := R) (f := P) (b := k), Category.assoc]
      _ = (piComparison R P ≫ Limits.Pi.map (fun i => R.map (Pmap i))) ≫
            Limits.Pi.π L' k := by
            simp only [L, L', Category.assoc, Limits.Pi.map_π]
  have hSingle : Limits.Pi.map (fun i => R.map (Pmap i)) ≫ eS'.hom =
      eS.hom ≫ R.map (Pmap j) :=
    productIsoOfUniqueSupport_map j hzero hzero' (fun i => R.map (Pmap i))
  have hCounit : R.map (Pmap j) ≫ cN'.hom = cN.hom ≫ φ j := by
    simpa [cN, cN', R, Pmap, ι] using
      (Scheme.Modules.restrictFunctorAdjCounitIso (ι j)).hom.naturality (φ j)
  have hRN : (sigmaModule_restrictIso V N j).hom = eP.hom ≫ eS.hom ≫ cN.hom := by
    simp [sigmaModule_restrictIso, eP, eS, cN, ι, P, L, R, hzero]
  have hRN' : (sigmaModule_restrictIso V N' j).hom = eP'.hom ≫ eS'.hom ≫ cN'.hom := by
    simp [sigmaModule_restrictIso, eP', eS', cN', ι, P', L', R, hzero']
  have hER0 : R.map (sigmaModuleMap V φ) ≫ eP'.hom ≫ eS'.hom ≫ cN'.hom =
      eP.hom ≫ eS.hom ≫ cN.hom ≫ φ j := by
    calc
      (R.map (sigmaModuleMap V φ) ≫ eP'.hom) ≫ eS'.hom ≫ cN'.hom
          = (eP.hom ≫ Limits.Pi.map (fun i => R.map (Pmap i))) ≫ eS'.hom ≫ cN'.hom := by
            rw [hProd]
      _ = eP.hom ≫ (Limits.Pi.map (fun i => R.map (Pmap i)) ≫ eS'.hom) ≫ cN'.hom := by
            simp only [Category.assoc]
      _ = eP.hom ≫ (eS.hom ≫ R.map (Pmap j)) ≫ cN'.hom := by
            rw [hSingle]
      _ = eP.hom ≫ eS.hom ≫ (R.map (Pmap j) ≫ cN'.hom) := by
            simp only [Category.assoc]
      _ = eP.hom ≫ eS.hom ≫ (cN.hom ≫ φ j) := by
            rw [hCounit]
      _ = (eP.hom ≫ eS.hom ≫ cN.hom) ≫ φ j := by
            simp only [Category.assoc]
  rw [hRN, hRN']
  exact hER0

/-- Pulling the coproduct module back along a summand recovers the corresponding factor. -/
noncomputable def sigmaModule_pullbackIso {I : Type} (V : I → Scheme.{0})
    (N : ∀ i, (V i).Modules) (j : I) :
    (Scheme.Modules.pullback (Sigma.ι V j)).obj (sigmaModule V N) ≅ N j :=
  ((Scheme.Modules.restrictFunctorIsoPullback (Sigma.ι V j)).app (sigmaModule V N)).symm ≪≫
    sigmaModule_restrictIso V N j

/-- The pullback comparisons `sigmaModule_pullbackIso` are natural in the family of maps. -/
theorem sigmaModuleMap_pullbackIso {I : Type} (V : I → Scheme.{0})
    {N N' : ∀ i, (V i).Modules} (φ : ∀ i, N i ⟶ N' i) (j : I) :
    (Scheme.Modules.pullback (Sigma.ι V j)).map (sigmaModuleMap V φ) ≫
        (sigmaModule_pullbackIso V N' j).hom =
      (sigmaModule_pullbackIso V N j).hom ≫ φ j := by
  let R := Scheme.Modules.restrictFunctor (Sigma.ι V j)
  let Pj := Scheme.Modules.pullback (Sigma.ι V j)
  let iso := Scheme.Modules.restrictFunctorIsoPullback (Sigma.ι V j)
  have hLeft : Pj.map (sigmaModuleMap V φ) ≫ (iso.app (sigmaModule V N')).inv =
      (iso.app (sigmaModule V N)).inv ≫ R.map (sigmaModuleMap V φ) := by
    have h := iso.hom.naturality (sigmaModuleMap V φ)
    simp only [Iso.app_inv]
    have hPj : Pj.map (sigmaModuleMap V φ) =
        iso.inv.app (sigmaModule V N) ≫ R.map (sigmaModuleMap V φ) ≫
          iso.hom.app (sigmaModule V N') := by
      calc
        Pj.map (sigmaModuleMap V φ)
            = (iso.inv.app (sigmaModule V N) ≫ iso.hom.app (sigmaModule V N)) ≫
                Pj.map (sigmaModuleMap V φ) := by
              rw [Iso.inv_hom_id_app, Category.id_comp]
        _ = iso.inv.app (sigmaModule V N) ≫
              (iso.hom.app (sigmaModule V N) ≫ Pj.map (sigmaModuleMap V φ)) :=
              Category.assoc _ _ _
        _ = iso.inv.app (sigmaModule V N) ≫
              (R.map (sigmaModuleMap V φ) ≫ iso.hom.app (sigmaModule V N')) := by
              rw [← h]
    calc
      Pj.map (sigmaModuleMap V φ) ≫ iso.inv.app (sigmaModule V N')
          = (iso.inv.app (sigmaModule V N) ≫ R.map (sigmaModuleMap V φ) ≫
              iso.hom.app (sigmaModule V N')) ≫ iso.inv.app (sigmaModule V N') := by
            rw [hPj]
      _ = iso.inv.app (sigmaModule V N) ≫ R.map (sigmaModuleMap V φ) := by
            simp only [Category.assoc]
            rw [Iso.hom_inv_id_app, Category.comp_id]
  have hER := sigmaModuleMap_restrictIso V φ j
  simp only [sigmaModule_pullbackIso, Iso.trans_hom, Iso.symm_hom]
  calc
    Pj.map (sigmaModuleMap V φ) ≫
        ((iso.app (sigmaModule V N')).inv ≫ (sigmaModule_restrictIso V N' j).hom)
        = (Pj.map (sigmaModuleMap V φ) ≫ (iso.app (sigmaModule V N')).inv) ≫
            (sigmaModule_restrictIso V N' j).hom := by
          rw [Category.assoc]
    _ = ((iso.app (sigmaModule V N)).inv ≫ R.map (sigmaModuleMap V φ)) ≫
            (sigmaModule_restrictIso V N' j).hom := by
          rw [hLeft]
    _ = (iso.app (sigmaModule V N)).inv ≫
            (R.map (sigmaModuleMap V φ) ≫ (sigmaModule_restrictIso V N' j).hom) := by
          rw [Category.assoc]
    _ = (iso.app (sigmaModule V N)).inv ≫
            ((sigmaModule_restrictIso V N j).hom ≫ φ j) := by
          rw [hER]
    _ = ((iso.app (sigmaModule V N)).inv ≫ (sigmaModule_restrictIso V N j).hom) ≫ φ j := by
          rw [Category.assoc]

/-- Given finite locally free sheaves `G₀ i`, `G₁ i` on the summands and a map `d i`
between them, there are finite locally free sheaves `F₀`, `F₁` on the coproduct and a map
`D : F₀ → F₁` whose pullbacks to the summands are identified with `G₀ i`, `G₁ i` in a way
that carries `D` to `d i`. -/
theorem exists_finiteLocallyFree_coproduct {I : Type} (V : I → Scheme.{0})
    (G₀ G₁ : ∀ i, FiniteLocallyFreeSheaf (V i))
    (d : ∀ i, G₀ i ⟶ G₁ i) :
    ∃ (F₀ F₁ : FiniteLocallyFreeSheaf (∐ V)) (D : F₀ ⟶ F₁)
      (e₀ : ∀ i, (FiniteLocallyFreeSheaf.pullback (Sigma.ι V i)).obj F₀ ≅ G₀ i)
      (e₁ : ∀ i, (FiniteLocallyFreeSheaf.pullback (Sigma.ι V i)).obj F₁ ≅ G₁ i),
      ∀ i, (FiniteLocallyFreeSheaf.pullback (Sigma.ι V i)).map D ≫ (e₁ i).hom =
        (e₀ i).hom ≫ d i := by
  classical
  let N₀ : ∀ i, (V i).Modules := fun i => (G₀ i).obj
  let N₁ : ∀ i, (V i).Modules := fun i => (G₁ i).obj
  let M₀ := sigmaModule V N₀
  let M₁ := sigmaModule V N₁
  have hM₀ : Scheme.Modules.isFiniteLocallyFree (∐ V) M₀ := by
    rw [AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback
      (AlgebraicGeometry.sigmaOpenCover V)]
    intro i
    exact ObjectProperty.prop_of_iso (P := Scheme.Modules.isFiniteLocallyFree (V i))
      (sigmaModule_pullbackIso V N₀ i).symm (G₀ i).property
  have hM₁ : Scheme.Modules.isFiniteLocallyFree (∐ V) M₁ := by
    rw [AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_iff_forall_pullback
      (AlgebraicGeometry.sigmaOpenCover V)]
    intro i
    exact ObjectProperty.prop_of_iso (P := Scheme.Modules.isFiniteLocallyFree (V i))
      (sigmaModule_pullbackIso V N₁ i).symm (G₁ i).property
  let F₀ : FiniteLocallyFreeSheaf (∐ V) := ⟨M₀, hM₀⟩
  let F₁ : FiniteLocallyFreeSheaf (∐ V) := ⟨M₁, hM₁⟩
  let φ : ∀ i, N₀ i ⟶ N₁ i := fun i => (d i).hom
  let D : F₀ ⟶ F₁ := ObjectProperty.homMk (sigmaModuleMap V φ)
  have e₀mod : ∀ i, (Scheme.Modules.pullback (Sigma.ι V i)).obj M₀ ≅ N₀ i :=
    fun i => sigmaModule_pullbackIso V N₀ i
  have e₁mod : ∀ i, (Scheme.Modules.pullback (Sigma.ι V i)).obj M₁ ≅ N₁ i :=
    fun i => sigmaModule_pullbackIso V N₁ i
  let h₀ : ∀ i, ((FiniteLocallyFreeSheaf.pullback (Sigma.ι V i)).obj F₀).obj =
      (Scheme.Modules.pullback (Sigma.ι V i)).obj F₀.obj :=
    fun i => FiniteLocallyFreeSheaf.pullback_obj_obj (Sigma.ι V i) F₀
  let h₁ : ∀ i, ((FiniteLocallyFreeSheaf.pullback (Sigma.ι V i)).obj F₁).obj =
      (Scheme.Modules.pullback (Sigma.ι V i)).obj F₁.obj :=
    fun i => FiniteLocallyFreeSheaf.pullback_obj_obj (Sigma.ι V i) F₁
  let e₀ : ∀ i, (FiniteLocallyFreeSheaf.pullback (Sigma.ι V i)).obj F₀ ≅ G₀ i :=
    fun i => ObjectProperty.isoMk _
      (eqToIso (h₀ i) ≪≫ sigmaModule_pullbackIso V N₀ i)
  let e₁ : ∀ i, (FiniteLocallyFreeSheaf.pullback (Sigma.ι V i)).obj F₁ ≅ G₁ i :=
    fun i => ObjectProperty.isoMk _
      (eqToIso (h₁ i) ≪≫ sigmaModule_pullbackIso V N₁ i)
  refine ⟨F₀, F₁, D, e₀, e₁, ?_⟩
  intro i
  apply ObjectProperty.hom_ext
  simp only [e₀, e₁, D, h₀, h₁, ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom,
    ObjectProperty.FullSubcategory.comp_hom, FiniteLocallyFreeSheaf.pullback_map_hom,
    Iso.trans_hom, eqToIso.hom]
  have hnat := sigmaModuleMap_pullbackIso V φ i
  simp only [Category.assoc]
  rw [cancel_epi (eqToHom (FiniteLocallyFreeSheaf.pullback_obj_obj (Sigma.ι V i) F₀))]
  rw [eqToHom_trans_assoc]
  have hself : eqToHom
      ((FiniteLocallyFreeSheaf.pullback_obj_obj (Sigma.ι V i) F₁).symm.trans
        (FiniteLocallyFreeSheaf.pullback_obj_obj (Sigma.ι V i) F₁)) =
      𝟙 ((Scheme.Modules.pullback (Sigma.ι V i)).obj (sigmaModule V N₁)) := by
    rfl
  rw [hself, Category.id_comp]
  exact hnat

end HodgeAtoms.Stack

