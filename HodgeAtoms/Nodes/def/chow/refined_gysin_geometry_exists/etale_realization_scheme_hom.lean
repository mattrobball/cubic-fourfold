module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.chart_comparison.realization_restrict
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization.api
import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.marked_section_cotangent_line.etale_module_realization_invertible_aux
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.geometric_chain_left_chart_section
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.iso_isEtaleSpaceHom
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization_finite_type
import StacksFrontier.AlgebraicGeometry.Descent.SectionsPullbackComparison.GeneratingFamily

/-!
# Extracting scheme module morphisms from morphisms of étale realizations

For an algebraic space `X` isomorphic to a scheme `U` via `e : X ≅ AlgSpace.ofScheme.obj U` and
quasi-coherent `𝒪_U`-modules `M` and `N`, any morphism of sheaves of modules
`φ : etaleModuleRealization X U e.hom M hM ⟶ etaleModuleRealization X U e.hom N hN`
induces a canonical morphism `ψ : M ⟶ N` in `U.Modules`, preserving identities and composition
(hence isomorphisms), and compatible with evaluation on every étale chart over `X`.
-/

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open HodgeAtoms.Stack

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

/-- An étale morphism `g : V ⟶ U` of schemes gives an object of the scheme-object étale site of
an algebraic space `X` identified with `U` via `e : X ≅ AlgSpace.ofScheme.obj U`. -/
private abbrev etaleChartObj (X : AlgSpace.{u}) (U : Scheme.{u}) (e : X ≅ AlgSpace.ofScheme.obj U)
    {V : Scheme.{u}} (g : V ⟶ U) [Etale g] :
    InducedCategory
      (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object) :=
  { object :=
      { V := AlgSpace.ofScheme.obj V
        v := CategoryTheory.Pseudofunctor.ofPresheafMap (AlgSpace.ofScheme.map g ≫ e.inv).hom
        isEtale := (isEtaleSpaceHom_iff (AlgSpace.ofScheme.map g ≫ e.inv)).mp
          (isEtaleSpaceHom_comp (AlgSpace.ofScheme.map g) e.inv
            ((schemeYoneda_morphism_isEtale_iff U V g).1 inferInstance)
            (iso_isEtaleSpaceHom e.symm)) }
    U := V
    chart := Iso.refl _ }

/-- The chart-to-base map of `etaleChartObj X U e g` along `e.hom` is `g`. -/
private theorem schemeChartToBase_etaleChartObj (X : AlgSpace.{u}) (U : Scheme.{u})
    (e : X ≅ AlgSpace.ofScheme.obj U) {V : Scheme.{u}} (g : V ⟶ U) [Etale g] :
    schemeChartToBase (etaleChartObj X U e g) (HodgeAtoms.Stack.ofPresheafHom e.hom.hom) = g := by
  have h := HodgeAtoms.schemeChartToBase_iso_chart_inv X U e (etaleChartObj X U e g)
    (HodgeAtoms.Stack.ofPresheafHom e.hom.hom) rfl
  have h2 : (etaleChartObj X U e g).chart.inv.hom ≫
      HodgeAtoms.homOfStrongTransAlg (A := AlgSpace.ofScheme.obj V) (B := X)
        (etaleChartObj X U e g).object.v = (AlgSpace.ofScheme.map g ≫ e.inv).hom := by
    have htr : HodgeAtoms.homOfStrongTransAlg (A := AlgSpace.ofScheme.obj V) (B := X)
        (etaleChartObj X U e g).object.v = (AlgSpace.ofScheme.map g ≫ e.inv).hom :=
      HodgeAtoms.homOfStrongTransAlg_ofPresheafHom (AlgSpace.ofScheme.map g ≫ e.inv).hom
    exact (Category.id_comp _).trans htr
  have h3 : (AlgSpace.ofScheme.map (schemeChartToBase (etaleChartObj X U e g)
        (HodgeAtoms.Stack.ofPresheafHom e.hom.hom))).hom ≫ e.inv.hom =
      (AlgSpace.ofScheme.map g).hom ≫ e.inv.hom :=
    h.symm.trans h2
  have h4 : AlgSpace.ofScheme.map (schemeChartToBase (etaleChartObj X U e g)
        (HodgeAtoms.Stack.ofPresheafHom e.hom.hom)) ≫ e.inv =
      AlgSpace.ofScheme.map g ≫ e.inv :=
    ObjectProperty.hom_ext _ h3
  exact AlgSpace.ofScheme.map_injective ((Iso.cancel_iso_hom_right _ _ e.symm).mp h4)

/-- A commuting triangle `k ≫ g₂ = g₁` of étale schemes over `U` gives a morphism in the
scheme-object étale site of `X`. -/
private def etaleChartHom (X : AlgSpace.{u}) (U : Scheme.{u}) (e : X ≅ AlgSpace.ofScheme.obj U)
    {V₁ V₂ : Scheme.{u}} (g₁ : V₁ ⟶ U) (g₂ : V₂ ⟶ U) [Etale g₁] [Etale g₂]
    (k : V₁ ⟶ V₂) (hk : k ≫ g₂ = g₁) :
    etaleChartObj X U e g₁ ⟶ etaleChartObj X U e g₂ :=
  InducedCategory.homMk
    (EtaleSiteHom.ofComponents (AlgSpace.ofScheme.map k)
      (fun T x => eqToIso (congrArg (fun u : X.obj.obj T =>
        (ULift.up (Discrete.mk u) : (ofAlgSpace X).toSchPseudofunctor.obj ⟨T⟩))
        (by
          have hm : AlgSpace.ofScheme.map g₁ ≫ e.inv =
              AlgSpace.ofScheme.map k ≫ (AlgSpace.ofScheme.map g₂ ≫ e.inv) := by
            rw [← Category.assoc, ← AlgSpace.ofScheme.map_comp, hk]
          exact congrArg (fun m : AlgSpace.ofScheme.obj V₁ ⟶ X => m.hom.app T x) hm)))
      (by intros; exact Subsingleton.elim _ _))

/-- The underlying map of chart schemes of `etaleChartHom` is `k`. -/
private theorem dmEtaleChartMap_etaleChartHom (X : AlgSpace.{u}) (U : Scheme.{u})
    (e : X ≅ AlgSpace.ofScheme.obj U) {V₁ V₂ : Scheme.{u}} (g₁ : V₁ ⟶ U) (g₂ : V₂ ⟶ U)
    [Etale g₁] [Etale g₂] (k : V₁ ⟶ V₂) (hk : k ≫ g₂ = g₁) :
    dmEtaleChartMap (Z := ofAlgSpace X)
      (W := etaleChartObj X U e g₂) (W' := etaleChartObj X U e g₁)
      (etaleChartHom X U e g₁ g₂ k hk).hom = k := by
  rw [dmEtaleChartMap_def]
  apply AlgSpace.ofScheme.map_injective
  rw [AlgSpace.ofScheme.map_preimage]
  change 𝟙 _ ≫ AlgSpace.ofScheme.map k ≫ 𝟙 _ = AlgSpace.ofScheme.map k
  rw [Category.id_comp, Category.comp_id]

/-- Equivalence between `Γ(M, O)` and global sections of the pullback of `M` along the chart map
of `etaleChartObj X U e O.ι`. -/
private def etaleOpenSectionsEquiv (X : AlgSpace.{u}) (U : Scheme.{u})
    (e : X ≅ AlgSpace.ofScheme.obj U) (M : U.Modules) (O : U.Opens) :
    Γ(M, O) ≃ Γ((Scheme.Modules.pullback
      (schemeChartToBase (etaleChartObj X U e O.ι)
        (HodgeAtoms.Stack.ofPresheafHom e.hom.hom))).obj M, ⊤) :=
  (Equiv.ofBijective (O.ι.pullbackSectionsLE M O ⊤ (fun x _ => x.2))
    (Scheme.Modules.bijective_pullbackSectionsLE_ι M O ⊤ rfl)).trans
    (Equiv.ofBijective
      (((Scheme.Modules.pullbackCongr (schemeChartToBase_etaleChartObj X U e O.ι)).inv.app M).app ⊤)
      (ConcreteCategory.bijective_of_isIso _))

private theorem etaleOpenSectionsEquiv_apply (X : AlgSpace.{u}) (U : Scheme.{u})
    (e : X ≅ AlgSpace.ofScheme.obj U) (M : U.Modules) (O : U.Opens) (s : Γ(M, O)) :
    etaleOpenSectionsEquiv X U e M O s =
      (schemeChartToBase (etaleChartObj X U e O.ι)
        (HodgeAtoms.Stack.ofPresheafHom e.hom.hom)).pullbackSectionsLE
        M O ⊤ (by rw [schemeChartToBase_etaleChartObj]; exact fun x _ => x.2) s :=
  HodgeAtoms.Stack.pullbackCongr_inv_app_pullbackSectionsLE
    (schemeChartToBase_etaleChartObj X U e O.ι) M O ⊤ (fun x _ => x.2)
    (by rw [schemeChartToBase_etaleChartObj]; exact fun x _ => x.2) s

/-- Underlying function on sections over an open `O : U.Opens` extracted from a morphism of étale
realizations. -/
private def etaleRealizationToSchemeHom_appFun (X : AlgSpace.{u}) (U : Scheme.{u})
    (e : X ≅ AlgSpace.ofScheme.obj U) (M N : U.Modules)
    (hM : M.IsQuasicoherent) (hN : N.IsQuasicoherent)
    (φ : etaleModuleRealization X U e.hom M hM ⟶ etaleModuleRealization X U e.hom N hN)
    (O : U.Opens) (s : Γ(M, O)) : Γ(N, O) :=
  (etaleOpenSectionsEquiv X U e N O).symm
    ((φ.val.app (op (etaleChartObj X U e O.ι))
      (ULift.up (etaleOpenSectionsEquiv X U e M O s))).down)

private theorem etaleRealizationToSchemeHom_appFun_add (X : AlgSpace.{u}) (U : Scheme.{u})
    (e : X ≅ AlgSpace.ofScheme.obj U) (M N : U.Modules)
    (hM : M.IsQuasicoherent) (hN : N.IsQuasicoherent)
    (φ : etaleModuleRealization X U e.hom M hM ⟶ etaleModuleRealization X U e.hom N hN)
    (O : U.Opens) (s₁ s₂ : Γ(M, O)) :
    etaleRealizationToSchemeHom_appFun X U e M N hM hN φ O (s₁ + s₂) =
      etaleRealizationToSchemeHom_appFun X U e M N hM hN φ O s₁ +
        etaleRealizationToSchemeHom_appFun X U e M N hM hN φ O s₂ := by
  have he_add : ∀ (P : U.Modules) (x y : Γ(P, O)),
      etaleOpenSectionsEquiv X U e P O (x + y) =
        etaleOpenSectionsEquiv X U e P O x + etaleOpenSectionsEquiv X U e P O y := fun P x y => by
    rw [etaleOpenSectionsEquiv_apply, etaleOpenSectionsEquiv_apply, etaleOpenSectionsEquiv_apply,
      map_add]
  apply (etaleOpenSectionsEquiv X U e N O).injective
  dsimp only [etaleRealizationToSchemeHom_appFun]
  rw [Equiv.apply_symm_apply, he_add N, Equiv.apply_symm_apply, Equiv.apply_symm_apply, he_add M]
  exact congrArg ULift.down (map_add (φ.val.app (op (etaleChartObj X U e O.ι))).hom _ _)

private theorem etaleRealizationToSchemeHom_appFun_smul (X : AlgSpace.{u}) (U : Scheme.{u})
    (e : X ≅ AlgSpace.ofScheme.obj U) (M N : U.Modules)
    (hM : M.IsQuasicoherent) (hN : N.IsQuasicoherent)
    (φ : etaleModuleRealization X U e.hom M hM ⟶ etaleModuleRealization X U e.hom N hN)
    (O : U.Opens) (r : Γ(U, O)) (s : Γ(M, O)) :
    etaleRealizationToSchemeHom_appFun X U e M N hM hN φ O (r • s) =
      r • etaleRealizationToSchemeHom_appFun X U e M N hM hN φ O s := by
  apply (etaleOpenSectionsEquiv X U e N O).injective
  dsimp only [etaleRealizationToSchemeHom_appFun]
  rw [Equiv.apply_symm_apply]
  let gO : O.toScheme ⟶ U := schemeChartToBase (etaleChartObj X U e O.ι)
    (HodgeAtoms.Stack.ofPresheafHom e.hom.hom)
  have hO : gO = O.ι := schemeChartToBase_etaleChartObj X U e O.ι
  have htopO : (⊤ : O.toScheme.Opens) ≤ gO ⁻¹ᵁ O := by rw [hO]; exact fun x _ => x.2
  let rtop : Γ(O.toScheme, ⊤) := O.topIso.inv.hom r
  let a : (chartRealizationStructureRingPresheaf (ofAlgSpace X).toSchPseudofunctor ⋙
        forget₂ CommRingCat RingCat).obj (op (etaleChartObj X U e O.ι)) :=
    (representedGlobalSectionsEvaluation O.toScheme).symm rtop
  have ha_eval : representedGlobalSectionsEvaluation O.toScheme
      (globalFunctionsMap (etaleChartObj X U e O.ι).chart.inv.hom a) = rtop := by
    have hid : globalFunctionsMap (etaleChartObj X U e O.ι).chart.inv.hom a = a :=
      HodgeAtoms.Stack.globalFunctionsMap_id_apply a
    rw [hid]
    exact (representedGlobalSectionsEvaluation O.toScheme).apply_symm_apply rtop
  have hsmul_pull : ∀ (P : U.Modules) (x : Γ(P, O)),
      gO.pullbackSectionsLE P O ⊤ htopO (r • x) = rtop • gO.pullbackSectionsLE P O ⊤ htopO x := by
    intro P x
    have h1 : gO.pullbackSectionsLE P O ⊤ htopO (r • x) =
        (gO.appLE O ⊤ htopO).hom r • gO.pullbackSectionsLE P O ⊤ htopO x :=
      map_smulₛₗ (gO.pullbackSectionsLE P O ⊤ htopO) r x
    have h2 : gO.appLE O ⊤ htopO = O.topIso.inv := by
      have h3 : ∀ (f₁ f₂ : O.toScheme ⟶ U) (hf : f₁ = f₂)
          (h₁ : (⊤ : O.toScheme.Opens) ≤ f₁ ⁻¹ᵁ O) (h₂ : (⊤ : O.toScheme.Opens) ≤ f₂ ⁻¹ᵁ O),
          f₁.appLE O ⊤ h₁ = f₂.appLE O ⊤ h₂ := fun f₁ f₂ hf _ _ => by subst hf; rfl
      exact (h3 gO O.ι hO _ _).trans
        (Stacks.AlgebraicGeometry.Scheme.Opens.ι_appLE_top O (fun x _ => x.2))
    exact h1.trans (congrArg (fun f : Γ(U, O) ⟶ Γ(O.toScheme, ⊤) =>
      f.hom r • gO.pullbackSectionsLE P O ⊤ htopO x) h2)
  let mO : (etaleModuleRealization X U e.hom M hM).val.obj (op (etaleChartObj X U e O.ι)) :=
    ULift.up (etaleOpenSectionsEquiv X U e M O s)
  have hM_smul : (a • mO).down = etaleOpenSectionsEquiv X U e M O (r • s) := by
    rw [etaleModuleRealization_smul_down, ha_eval]
    dsimp only [mO]
    rw [etaleOpenSectionsEquiv_apply, etaleOpenSectionsEquiv_apply, hsmul_pull M s]
  have hN_smul : (a • (φ.val.app (op (etaleChartObj X U e O.ι)) mO)).down =
      etaleOpenSectionsEquiv X U e N O
        (r • (etaleOpenSectionsEquiv X U e N O).symm
          ((φ.val.app (op (etaleChartObj X U e O.ι)) mO).down)) := by
    rw [etaleModuleRealization_smul_down, ha_eval, etaleOpenSectionsEquiv_apply, hsmul_pull N,
      ← etaleOpenSectionsEquiv_apply, Equiv.apply_symm_apply]
  have hphi_smul := congrArg ULift.down
    ((φ.val.app (op (etaleChartObj X U e O.ι))).hom.map_smul a mO)
  have hM_ulift : (ULift.up (etaleOpenSectionsEquiv X U e M O (r • s)) :
      (etaleModuleRealization X U e.hom M hM).val.obj (op (etaleChartObj X U e O.ι))) = a • mO :=
    ULift.ext hM_smul.symm
  exact (congrArg (fun z => (φ.val.app (op (etaleChartObj X U e O.ι)) z).down) hM_ulift).trans
    (hphi_smul.trans hN_smul)

private theorem etaleRealization_nat_of_chartHom (X : AlgSpace.{u}) (U : Scheme.{u})
    (e : X ≅ AlgSpace.ofScheme.obj U) (M N : U.Modules)
    (hM : M.IsQuasicoherent) (hN : N.IsQuasicoherent)
    (φ : etaleModuleRealization X U e.hom M hM ⟶ etaleModuleRealization X U e.hom N hN)
    {T₁ T₂ : InducedCategory (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)}
    (f : T₁ ⟶ T₂)
    {O₁ O₂ : U.Opens} (hle : O₁ ⟶ O₂)
    (htop₁ : (⊤ : T₁.U.Opens) ≤
      (schemeChartToBase T₁ (HodgeAtoms.Stack.ofPresheafHom e.hom.hom)) ⁻¹ᵁ O₁)
    (htop₂ : (⊤ : T₂.U.Opens) ≤
      (schemeChartToBase T₂ (HodgeAtoms.Stack.ofPresheafHom e.hom.hom)) ⁻¹ᵁ O₂)
    (htop₁₂ : (⊤ : T₁.U.Opens) ≤
      (schemeChartToBase T₁ (HodgeAtoms.Stack.ofPresheafHom e.hom.hom)) ⁻¹ᵁ O₂)
    (s : Γ(M, O₂)) (t : Γ(N, O₂))
    (hφ₂ : (φ.val.app (op T₂) (ULift.up ((schemeChartToBase T₂
        (HodgeAtoms.Stack.ofPresheafHom e.hom.hom)).pullbackSectionsLE M O₂ ⊤ htop₂ s))).down =
      (schemeChartToBase T₂ (HodgeAtoms.Stack.ofPresheafHom e.hom.hom)).pullbackSectionsLE
        N O₂ ⊤ htop₂ t) :
    (φ.val.app (op T₁) (ULift.up ((schemeChartToBase T₁
        (HodgeAtoms.Stack.ofPresheafHom e.hom.hom)).pullbackSectionsLE M O₁ ⊤ htop₁
        (M.presheaf.map hle.op s)))).down =
      (schemeChartToBase T₁ (HodgeAtoms.Stack.ofPresheafHom e.hom.hom)).pullbackSectionsLE
        N O₁ ⊤ htop₁ (N.presheaf.map hle.op t) := by
  let g₁ := schemeChartToBase T₁ (HodgeAtoms.Stack.ofPresheafHom e.hom.hom)
  let g₂ := schemeChartToBase T₂ (HodgeAtoms.Stack.ofPresheafHom e.hom.hom)
  have hres : ∀ (P : U.Modules) (hP : P.IsQuasicoherent) (x : Γ(P, O₂)),
      ((etaleModuleRealization X U e.hom P hP).val.map f.op
        (ULift.up (g₂.pullbackSectionsLE P O₂ ⊤ htop₂ x))).down =
      g₁.pullbackSectionsLE P O₁ ⊤ htop₁ (P.presheaf.map hle.op x) := by
    intro P hP x
    rw [etaleModuleRealization_map_down_eq]
    have hbig := Scheme.Modules.bigSectionsRestrict_pullbackSectionsLE P
      (Over.homMk
        (U := Over.mk g₁) (V := Over.mk g₂)
        (dmEtaleChartMap (Z := ofAlgSpace X) (W := T₂) (W' := T₁) f.hom)
        (dmEtaleChartMap_comp_schemeChartToBase f _))
      O₂ htop₂ htop₁₂ x
    exact hbig.trans (Scheme.Hom.pullbackSectionsLE_map (g := g₁) (M := P) (U := O₂) (U' := O₁)
      (V := ⊤) (hV := htop₁₂) hle htop₁ x).symm
  have hnat := congrArg ULift.down
    (PresheafOfModules.naturality_apply φ.val f.op
      (ULift.up (g₂.pullbackSectionsLE M O₂ ⊤ htop₂ s)))
  have hL : (ULift.up (g₁.pullbackSectionsLE M O₁ ⊤ htop₁ (M.presheaf.map hle.op s)) :
      (etaleModuleRealization X U e.hom M hM).val.obj (op T₁)) =
      (etaleModuleRealization X U e.hom M hM).val.map f.op
        (ULift.up (g₂.pullbackSectionsLE M O₂ ⊤ htop₂ s)) :=
    ULift.ext (hres M hM s).symm
  have hR : ((etaleModuleRealization X U e.hom N hN).val.map f.op
      (φ.val.app (op T₂) (ULift.up (g₂.pullbackSectionsLE M O₂ ⊤ htop₂ s)))).down =
      g₁.pullbackSectionsLE N O₁ ⊤ htop₁ (N.presheaf.map hle.op t) :=
    (congrArg (fun z => ((etaleModuleRealization X U e.hom N hN).val.map f.op z).down)
      (ULift.ext hφ₂)).trans (hres N hN t)
  exact (congrArg (fun z => (φ.val.app (op T₁) z).down) hL).trans (hnat.trans hR)

private theorem etaleRealizationToSchemeHom_appFun_nat (X : AlgSpace.{u}) (U : Scheme.{u})
    (e : X ≅ AlgSpace.ofScheme.obj U) (M N : U.Modules)
    (hM : M.IsQuasicoherent) (hN : N.IsQuasicoherent)
    (φ : etaleModuleRealization X U e.hom M hM ⟶ etaleModuleRealization X U e.hom N hN)
    {O₁ O₂ : U.Opens} (hle : O₁ ⟶ O₂) (s : Γ(M, O₂)) :
    etaleRealizationToSchemeHom_appFun X U e M N hM hN φ O₁ (M.presheaf.map hle.op s) =
      N.presheaf.map hle.op (etaleRealizationToSchemeHom_appFun X U e M N hM hN φ O₂ s) := by
  apply (etaleOpenSectionsEquiv X U e N O₁).injective
  dsimp only [etaleRealizationToSchemeHom_appFun]
  rw [Equiv.apply_symm_apply, etaleOpenSectionsEquiv_apply, etaleOpenSectionsEquiv_apply]
  have htop₁ : (⊤ : O₁.toScheme.Opens) ≤
      (schemeChartToBase (etaleChartObj X U e O₁.ι)
        (HodgeAtoms.Stack.ofPresheafHom e.hom.hom)) ⁻¹ᵁ O₁ := by
    rw [schemeChartToBase_etaleChartObj]; exact fun x _ => x.2
  have htop₂ : (⊤ : O₂.toScheme.Opens) ≤
      (schemeChartToBase (etaleChartObj X U e O₂.ι)
        (HodgeAtoms.Stack.ofPresheafHom e.hom.hom)) ⁻¹ᵁ O₂ := by
    rw [schemeChartToBase_etaleChartObj]; exact fun x _ => x.2
  have htop₁₂ : (⊤ : O₁.toScheme.Opens) ≤
      (schemeChartToBase (etaleChartObj X U e O₁.ι)
        (HodgeAtoms.Stack.ofPresheafHom e.hom.hom)) ⁻¹ᵁ O₂ := by
    rw [schemeChartToBase_etaleChartObj]; exact fun x _ => hle.le x.2
  refine etaleRealization_nat_of_chartHom X U e M N hM hN φ
    (etaleChartHom X U e O₁.ι O₂.ι (U.homOfLE hle.le) (Scheme.homOfLE_ι U hle.le))
    hle htop₁ htop₂ htop₁₂ s _ ?_
  rw [← etaleOpenSectionsEquiv_apply, ← etaleOpenSectionsEquiv_apply, Equiv.apply_symm_apply]

/-- Extract a morphism of `𝒪_U`-modules `M ⟶ N` from a morphism of their étale realizations on
an algebraic space `X` identified with `U` via `e : X ≅ AlgSpace.ofScheme.obj U`. -/
def etaleRealizationToSchemeHom (X : AlgSpace.{u}) (U : Scheme.{u})
    (e : X ≅ AlgSpace.ofScheme.obj U) (M N : U.Modules)
    (hM : M.IsQuasicoherent) (hN : N.IsQuasicoherent)
    (φ : etaleModuleRealization X U e.hom M hM ⟶ etaleModuleRealization X U e.hom N hN) :
    M ⟶ N :=
  ⟨{ app := fun O => ModuleCat.ofHom
        { toFun := etaleRealizationToSchemeHom_appFun X U e M N hM hN φ O.unop
          map_add' := etaleRealizationToSchemeHom_appFun_add X U e M N hM hN φ O.unop
          map_smul' := etaleRealizationToSchemeHom_appFun_smul X U e M N hM hN φ O.unop }
     naturality := fun {_ _} hle => by
       ext s
       exact etaleRealizationToSchemeHom_appFun_nat X U e M N hM hN φ hle.unop s }⟩

/-- Characterization of `etaleRealizationToSchemeHom` on `etaleChartObj X U e O.ι`. -/
private theorem etaleRealizationToSchemeHom_app_spec_open (X : AlgSpace.{u}) (U : Scheme.{u})
    (e : X ≅ AlgSpace.ofScheme.obj U) (M N : U.Modules)
    (hM : M.IsQuasicoherent) (hN : N.IsQuasicoherent)
    (φ : etaleModuleRealization X U e.hom M hM ⟶ etaleModuleRealization X U e.hom N hN)
    (O : U.Opens) (s : Γ(M, O)) :
    let gO := schemeChartToBase (etaleChartObj X U e O.ι)
      (HodgeAtoms.Stack.ofPresheafHom e.hom.hom)
    gO.pullbackSectionsLE N O ⊤
        (by dsimp only [gO]; rw [schemeChartToBase_etaleChartObj]; exact fun x _ => x.2)
        ((etaleRealizationToSchemeHom X U e M N hM hN φ).app O s) =
      (φ.val.app (op (etaleChartObj X U e O.ι))
        (ULift.up (gO.pullbackSectionsLE M O ⊤
          (by dsimp only [gO]; rw [schemeChartToBase_etaleChartObj]; exact fun x _ => x.2) s))).down := by
  intro gO
  rw [← etaleOpenSectionsEquiv_apply X U e N O, ← etaleOpenSectionsEquiv_apply X U e M O]
  exact (etaleOpenSectionsEquiv X U e N O).apply_symm_apply _

/-- Characterization of `etaleRealizationToSchemeHom` on any étale chart `T` over `X` whose image
lies in an open `O : U.Opens`. -/
theorem etaleRealizationToSchemeHom_app_spec (X : AlgSpace.{u}) (U : Scheme.{u})
    (e : X ≅ AlgSpace.ofScheme.obj U) (M N : U.Modules)
    (hM : M.IsQuasicoherent) (hN : N.IsQuasicoherent)
    (φ : etaleModuleRealization X U e.hom M hM ⟶ etaleModuleRealization X U e.hom N hN)
    (T : InducedCategory
      (AlgebraicSpaceEtaleObject (ofAlgSpace X).toSchPseudofunctor)
      (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object))
    (O : U.Opens)
    (hO : (⊤ : T.U.Opens) ≤ (schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom e.hom.hom)) ⁻¹ᵁ O)
    (s : Γ(M, O)) :
    let g := schemeChartToBase T (HodgeAtoms.Stack.ofPresheafHom e.hom.hom)
    g.pullbackSectionsLE N O ⊤ hO ((etaleRealizationToSchemeHom X U e M N hM hN φ).app O s) =
      (φ.val.app (op T) (ULift.up (g.pullbackSectionsLE M O ⊤ hO s))).down := by
  intro g
  let k : T.U ⟶ O.toScheme := (Scheme.topIso T.U).inv ≫ g.resLE O ⊤ hO
  have hk : k ≫ O.ι = g := by
    dsimp only [k]
    rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Scheme.topIso_hom, Iso.inv_hom_id_assoc]
  let φf : T.object.V ⟶ (etaleChartObj X U e O.ι).object.V := T.chart.hom ≫ AlgSpace.ofScheme.map k
  have hchart := HodgeAtoms.schemeChartToBase_iso_chart_inv X U e T
    (HodgeAtoms.Stack.ofPresheafHom e.hom.hom) rfl
  have hφ_eq : (φf ≫ (AlgSpace.ofScheme.map O.ι ≫ e.inv)).hom =
      HodgeAtoms.homOfStrongTransAlg T.object.v := by
    have h1 : T.chart.hom.hom ≫ (AlgSpace.ofScheme.map g ≫ e.inv).hom =
        HodgeAtoms.homOfStrongTransAlg T.object.v := by
      have h2 := congrArg (T.chart.hom.hom ≫ ·) hchart.symm
      have h4 : T.chart.hom.hom ≫ T.chart.inv.hom ≫ HodgeAtoms.homOfStrongTransAlg T.object.v =
          HodgeAtoms.homOfStrongTransAlg T.object.v := by
        rw [← Category.assoc]
        have hinv : T.chart.hom.hom ≫ T.chart.inv.hom = 𝟙 T.object.V.obj :=
          congrArg (fun m : T.object.V ⟶ T.object.V => m.hom) T.chart.hom_inv_id
        rw [hinv, Category.id_comp]
      exact h2.trans h4
    have h5 : φf ≫ (AlgSpace.ofScheme.map O.ι ≫ e.inv) =
        T.chart.hom ≫ (AlgSpace.ofScheme.map g ≫ e.inv) := by
      dsimp only [φf]
      rw [Category.assoc, ← Category.assoc (AlgSpace.ofScheme.map k), ← AlgSpace.ofScheme.map_comp, hk]
    exact (congrArg (fun m : T.object.V ⟶ X => m.hom) h5).trans h1
  let f : T ⟶ etaleChartObj X U e O.ι :=
    InducedCategory.homMk
      (EtaleSiteHom.ofComponents φf
        (fun S x => eqToIso (by
          have hval := congrArg (fun η => η.app S x) hφ_eq
          exact congrArg (fun u : X.obj.obj S =>
            (ULift.up (Discrete.mk u) : (ofAlgSpace X).toSchPseudofunctor.obj ⟨S⟩)) hval.symm))
        (by intros; exact Subsingleton.elim _ _))
  let gO := schemeChartToBase (etaleChartObj X U e O.ι) (HodgeAtoms.Stack.ofPresheafHom e.hom.hom)
  have hOeq : gO = O.ι := schemeChartToBase_etaleChartObj X U e O.ι
  have htopO : (⊤ : O.toScheme.Opens) ≤ gO ⁻¹ᵁ O := by rw [hOeq]; exact fun x _ => x.2
  have hres : ∀ (P : U.Modules) (hP : P.IsQuasicoherent) (x : Γ(P, O)),
      ((etaleModuleRealization X U e.hom P hP).val.map f.op
        (ULift.up (gO.pullbackSectionsLE P O ⊤ htopO x))).down =
      g.pullbackSectionsLE P O ⊤ hO x := by
    intro P hP x
    rw [etaleModuleRealization_map_down_eq]
    exact Scheme.Modules.bigSectionsRestrict_pullbackSectionsLE P
      (Over.homMk
        (U := Over.mk g) (V := Over.mk gO)
        (dmEtaleChartMap (Z := ofAlgSpace X) (W := etaleChartObj X U e O.ι) (W' := T) f.hom)
        (dmEtaleChartMap_comp_schemeChartToBase f _))
      O htopO hO x
  have hspec0 := etaleRealizationToSchemeHom_app_spec_open X U e M N hM hN φ O s
  have hnat := congrArg ULift.down
    (PresheafOfModules.naturality_apply φ.val f.op
      (ULift.up (gO.pullbackSectionsLE M O ⊤ htopO s)))
  have hL : (ULift.up (g.pullbackSectionsLE M O ⊤ hO s) :
      (etaleModuleRealization X U e.hom M hM).val.obj (op T)) =
      (etaleModuleRealization X U e.hom M hM).val.map f.op
        (ULift.up (gO.pullbackSectionsLE M O ⊤ htopO s)) :=
    ULift.ext (hres M hM s).symm
  have hR : ((etaleModuleRealization X U e.hom N hN).val.map f.op
      (φ.val.app (op (etaleChartObj X U e O.ι))
        (ULift.up (gO.pullbackSectionsLE M O ⊤ htopO s)))).down =
      g.pullbackSectionsLE N O ⊤ hO ((etaleRealizationToSchemeHom X U e M N hM hN φ).app O s) := by
    have h1 : φ.val.app (op (etaleChartObj X U e O.ι))
        (ULift.up (gO.pullbackSectionsLE M O ⊤ htopO s)) =
        ULift.up (gO.pullbackSectionsLE N O ⊤ htopO
          ((etaleRealizationToSchemeHom X U e M N hM hN φ).app O s)) :=
      ULift.ext hspec0.symm
    rw [h1]
    exact hres N hN ((etaleRealizationToSchemeHom X U e M N hM hN φ).app O s)
  exact hR.symm.trans (hnat.symm.trans (congrArg (fun z => (φ.val.app (op T) z).down) hL.symm))

/-- `etaleRealizationToSchemeHom` sends the identity to the identity. -/
theorem etaleRealizationToSchemeHom_id (X : AlgSpace.{u}) (U : Scheme.{u})
    (e : X ≅ AlgSpace.ofScheme.obj U) (M : U.Modules) (hM : M.IsQuasicoherent) :
    etaleRealizationToSchemeHom X U e M M hM hM (𝟙 _) = 𝟙 M := by
  apply Scheme.Modules.hom_ext
  intro O
  ext s
  apply (etaleOpenSectionsEquiv X U e M O).injective
  rw [etaleOpenSectionsEquiv_apply, etaleOpenSectionsEquiv_apply]
  exact etaleRealizationToSchemeHom_app_spec_open X U e M M hM hM (𝟙 _) O s

/-- `etaleRealizationToSchemeHom` preserves composition. -/
theorem etaleRealizationToSchemeHom_comp (X : AlgSpace.{u}) (U : Scheme.{u})
    (e : X ≅ AlgSpace.ofScheme.obj U) {M N P : U.Modules}
    (hM : M.IsQuasicoherent) (hN : N.IsQuasicoherent) (hP : P.IsQuasicoherent)
    (φ : etaleModuleRealization X U e.hom M hM ⟶ etaleModuleRealization X U e.hom N hN)
    (ψ : etaleModuleRealization X U e.hom N hN ⟶ etaleModuleRealization X U e.hom P hP) :
    etaleRealizationToSchemeHom X U e M P hM hP (φ ≫ ψ) =
      etaleRealizationToSchemeHom X U e M N hM hN φ ≫
        etaleRealizationToSchemeHom X U e N P hN hP ψ := by
  apply Scheme.Modules.hom_ext
  intro O
  ext s
  apply (etaleOpenSectionsEquiv X U e P O).injective
  rw [etaleOpenSectionsEquiv_apply, etaleOpenSectionsEquiv_apply]
  have h1 := etaleRealizationToSchemeHom_app_spec_open X U e M P hM hP (φ ≫ ψ) O s
  have h2 := etaleRealizationToSchemeHom_app_spec_open X U e M N hM hN φ O s
  have h3 := etaleRealizationToSchemeHom_app_spec_open X U e N P hN hP ψ O
    ((etaleRealizationToSchemeHom X U e M N hM hN φ).app O s)
  refine h1.trans ?_
  refine Eq.trans ?_ h3.symm
  exact congrArg (fun z => (ψ.val.app (op (etaleChartObj X U e O.ι)) z).down) (ULift.ext h2.symm)

/-- Extract an isomorphism of `𝒪_U`-modules `M ≅ N` from an isomorphism of their étale
realizations. -/
def etaleRealizationToSchemeIso (X : AlgSpace.{u}) (U : Scheme.{u})
    (e : X ≅ AlgSpace.ofScheme.obj U) (M N : U.Modules)
    (hM : M.IsQuasicoherent) (hN : N.IsQuasicoherent)
    (φ : etaleModuleRealization X U e.hom M hM ≅ etaleModuleRealization X U e.hom N hN) :
    M ≅ N where
  hom := etaleRealizationToSchemeHom X U e M N hM hN φ.hom
  inv := etaleRealizationToSchemeHom X U e N M hN hM φ.inv
  hom_inv_id := by
    rw [← etaleRealizationToSchemeHom_comp, φ.hom_inv_id, etaleRealizationToSchemeHom_id]
  inv_hom_id := by
    rw [← etaleRealizationToSchemeHom_comp, φ.inv_hom_id, etaleRealizationToSchemeHom_id]

end HodgeAtoms.Stack
