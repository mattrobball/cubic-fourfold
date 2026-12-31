module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Pullback
import TauCeti.AlgebraicGeometry.Sites.Big.SmallZariski
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.restriction_base_compatibility
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.etale_module_realization.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.dm_etale_chart_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_etale_comparison_public.schemeYoneda_morphism_isEtale_iff
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.child1_2
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_hom_is_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.artin_stack_public.algebraicSpace_isDeligneMumford
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_public.isEtaleSpaceHom_comp
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.test_scheme_cover_local_lifting_child1_private.helpers_0
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition
import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom_composition.homOfStrongTrans_app
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_chart_map_composition
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composition_representable_etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category.api

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u v

open Opposite MonoidalClosed

set_option quotPrecheck false

local notation "Charts" X => InducedCategory (AlgebraicSpaceEtaleObject
  (ofAlgSpace X).toSchPseudofunctor)
  (fun A : SchemeChartEtaleObjectData (ofAlgSpace X).toSchPseudofunctor => A.object)

variable {S Y T : Scheme.{u}} (q : Y ⟶ S) (b : T ⟶ S)
    (J : T.Modules) (hJ : J.IsQuasicoherent)
    (X : AlgSpace.{u}) (bX : X ⟶ AlgSpace.ofScheme.obj S)
    (π : X ⟶ AlgSpace.ofScheme.obj T) (hπ : π ≫ AlgSpace.ofScheme.map b = bX)
    (f : X ⟶ AlgSpace.ofScheme.obj Y) (hf : f ≫ AlgSpace.ofScheme.map q = bX)

/-- A `Γ(D, ⊤)`-linear family on big sections over étale `D → S`, natural for
`bigSectionsRestrict` along scheme arrows over `S`, comes from a unique morphism
`A ⟶ B`, read off on the open subschemes of `S`. -/
private theorem coefficientHom_of_etaleFamily {S : Scheme.{u}} {A B : S.Modules}
    (fam : ∀ (T : Over S), Etale T.hom →
      Γ((Scheme.Modules.pullback T.hom).obj A, ⊤) →ₗ[Γ(T.left, ⊤)]
        Γ((Scheme.Modules.pullback T.hom).obj B, ⊤))
    (hnat : ∀ {T' T : Over S} (hT' : Etale T'.hom) (hT : Etale T.hom) (f : T' ⟶ T)
      (s : Γ((Scheme.Modules.pullback T.hom).obj A, ⊤)),
      fam T' hT' (Scheme.Modules.bigSectionsRestrict A f s) =
        Scheme.Modules.bigSectionsRestrict B f (fam T hT s)) :
    ∃! φ : A ⟶ B, ∀ (U : S.Opens)
      (t : Γ((Scheme.Modules.pullback U.ι).obj A, ⊤)),
      ((Scheme.bigPresheafFunctor S).map φ).app (op (Over.mk U.ι)) t =
        fam (Over.mk U.ι) (inferInstanceAs (Etale U.ι)) t := by
  let tr : ∀ U : S.Opens, Γ(A, U) →+ Γ(B, U) := fun U =>
    (B.bigPresheafOpensAddEquiv U).symm.toAddMonoidHom.comp
      ((fam (Over.mk U.ι) (inferInstanceAs (Etale U.ι))).toAddMonoidHom.comp
        (A.bigPresheafOpensAddEquiv U).toAddMonoidHom)
  have htr : ∀ (U : S.Opens) (s : Γ(A, U)),
      B.bigPresheafOpensAddEquiv U (tr U s) =
        fam (Over.mk U.ι) (inferInstanceAs (Etale U.ι))
          (A.bigPresheafOpensAddEquiv U s) :=
    fun U s => AddEquiv.apply_symm_apply _ _
  have hsmul : ∀ (U : S.Opens) (r : Γ(S, U)) (s : Γ(A, U)),
      tr U (r • s) = r • tr U s := by
    intro U r s
    apply (B.bigPresheafOpensAddEquiv U).injective
    simp only [htr, Scheme.Modules.bigPresheafOpensAddEquiv_smul, map_smul]
  have hnatU : ∀ {W V : S.Opens} (h : W ≤ V) (s : Γ(A, V)),
      tr W (A.presheaf.map (homOfLE h).op s) =
        B.presheaf.map (homOfLE h).op (tr V s) := by
    intro W V h s
    apply (B.bigPresheafOpensAddEquiv W).injective
    have hA := (Scheme.Modules.bigPresheaf_map_bigPresheafOpensAddEquiv A h s).symm
    rw [Scheme.Modules.bigPresheaf_map_apply] at hA
    have hB := (Scheme.Modules.bigPresheaf_map_bigPresheafOpensAddEquiv B h (tr V s)).symm
    rw [Scheme.Modules.bigPresheaf_map_apply, htr] at hB
    rw [htr, hA, hB]
    exact hnat (inferInstanceAs (Etale W.ι)) (inferInstanceAs (Etale V.ι))
      (Over.homMk (S.homOfLE h) (by simp) : Over.mk W.ι ⟶ Over.mk V.ι)
      (A.bigPresheafOpensAddEquiv V s)
  let φ : A ⟶ B :=
    ⟨PresheafOfModules.homMk
      { app W := AddCommGrpCat.ofHom (tr W.unop)
        naturality _ _ i := by
          ext s
          exact hnatU i.unop.le s }
      fun W r s => hsmul W.unop r s⟩
  have hφapp : ∀ (U : S.Opens) (s : Γ(A, U)), φ.app U s = tr U s :=
    fun U s => rfl
  have hex : ∀ (U : S.Opens) (t : Γ((Scheme.Modules.pullback U.ι).obj A, ⊤)),
      ((Scheme.bigPresheafFunctor S).map φ).app (op (Over.mk U.ι)) t =
        fam (Over.mk U.ι) (inferInstanceAs (Etale U.ι)) t := by
    intro U t
    rw [Scheme.bigPresheafFunctor_map_app_apply]
    have key := Scheme.Modules.bigPresheafOpensAddEquiv_naturality φ U
      ((A.bigPresheafOpensAddEquiv U).symm t)
    rw [hφapp, htr, AddEquiv.apply_symm_apply] at key
    exact key
  refine ⟨φ, hex, ?_⟩
  intro ψ hψ
  apply Scheme.Modules.hom_ext
  intro U
  ext s
  apply (B.bigPresheafOpensAddEquiv U).injective
  rw [← Scheme.Modules.bigPresheafOpensAddEquiv_naturality ψ U s,
    ← Scheme.Modules.bigPresheafOpensAddEquiv_naturality φ U s]
  have hψ' : ((Scheme.Modules.pullback U.ι).map ψ).app ⊤
        (A.bigPresheafOpensAddEquiv U s) =
      fam (Over.mk U.ι) (inferInstanceAs (Etale U.ι))
        (A.bigPresheafOpensAddEquiv U s) := by
    have h := hψ U (A.bigPresheafOpensAddEquiv U s)
    rw [Scheme.bigPresheafFunctor_map_app_apply] at h
    exact h
  have hφ' : ((Scheme.Modules.pullback U.ι).map φ).app ⊤
        (A.bigPresheafOpensAddEquiv U s) =
      fam (Over.mk U.ι) (inferInstanceAs (Etale U.ι))
        (A.bigPresheafOpensAddEquiv U s) := by
    have h := hex U (A.bigPresheafOpensAddEquiv U s)
    rw [Scheme.bigPresheafFunctor_map_app_apply] at h
    exact h
  exact hψ'.trans hφ'.symm

/-- A morphism `A ⟶ B` agreeing with a natural étale family on the open
inclusions of `S` agrees with it at every étale `T → S`. -/
private theorem coefficientHom_matches_etaleFamily {S : Scheme.{u}} {A B : S.Modules}
    (fam : ∀ (T : Over S), Etale T.hom →
      Γ((Scheme.Modules.pullback T.hom).obj A, ⊤) →ₗ[Γ(T.left, ⊤)]
        Γ((Scheme.Modules.pullback T.hom).obj B, ⊤))
    (hnat : ∀ {T' T : Over S} (hT' : Etale T'.hom) (hT : Etale T.hom) (f : T' ⟶ T)
      (s : Γ((Scheme.Modules.pullback T.hom).obj A, ⊤)),
      fam T' hT' (Scheme.Modules.bigSectionsRestrict A f s) =
        Scheme.Modules.bigSectionsRestrict B f (fam T hT s))
    (φ : A ⟶ B)
    (hφ : ∀ (U : S.Opens)
      (t : Γ((Scheme.Modules.pullback U.ι).obj A, ⊤)),
      ((Scheme.bigPresheafFunctor S).map φ).app (op (Over.mk U.ι)) t =
        fam (Over.mk U.ι) (inferInstanceAs (Etale U.ι)) t) :
    ∀ (T : Over S) (hT : Etale T.hom)
      (t : Γ((Scheme.Modules.pullback T.hom).obj A, ⊤)),
      ((Scheme.bigPresheafFunctor S).map φ).app (op T) t = fam T hT t := by
  intro T hT t
  have hW : ∀ W : T.left.Opens, Etale (W.ι ≫ T.hom) := fun W => by
    haveI : Etale T.hom := hT
    exact Etale.etale_comp W.ι T.hom
  let tr : ∀ W : T.left.Opens,
      Γ((Scheme.Modules.pullback T.hom).obj A, W) →+
        Γ((Scheme.Modules.pullback T.hom).obj B, W) := fun W =>
    (B.bigOpenAddEquiv T W).symm.toAddMonoidHom.comp
      ((fam (Over.mk (W.ι ≫ T.hom)) (hW W)).toAddMonoidHom.comp
        (A.bigOpenAddEquiv T W).toAddMonoidHom)
  have htr : ∀ (W : T.left.Opens)
      (s : Γ((Scheme.Modules.pullback T.hom).obj A, W)),
      B.bigOpenAddEquiv T W (tr W s) =
        fam (Over.mk (W.ι ≫ T.hom)) (hW W) (A.bigOpenAddEquiv T W s) :=
    fun W s => AddEquiv.apply_symm_apply _ _
  have hsmul : ∀ (W : T.left.Opens) (r : Γ(T.left, W))
      (s : Γ((Scheme.Modules.pullback T.hom).obj A, W)),
      tr W (r • s) = r • tr W s := by
    intro W r s
    apply (B.bigOpenAddEquiv T W).injective
    simp only [htr, Scheme.Modules.bigOpenAddEquiv_smul, map_smul]
  have hnatU : ∀ {W V : T.left.Opens} (h : W ≤ V)
      (s : Γ((Scheme.Modules.pullback T.hom).obj A, V)),
      tr W ((((Scheme.Modules.pullback T.hom).obj A).presheaf.map
          (homOfLE h).op) s) =
        (((Scheme.Modules.pullback T.hom).obj B).presheaf.map (homOfLE h).op)
          (tr V s) := by
    intro W V h s
    have key : ∀ (M : S.Modules)
        (u : Γ((Scheme.Modules.pullback T.hom).obj M, V)),
        M.bigOpenAddEquiv T W
            ((((Scheme.Modules.pullback T.hom).obj M).presheaf.map
              (homOfLE h).op) u) =
          Scheme.Modules.bigSectionsRestrict M
            (Over.homMk (T.left.homOfLE h) (by simp) :
              Over.mk (W.ι ≫ T.hom) ⟶ Over.mk (V.ι ≫ T.hom))
            (M.bigOpenAddEquiv T V u) := by
      intro M u
      rw [Scheme.Modules.bigOpenAddEquiv_apply, Scheme.Modules.bigOpenAddEquiv_apply,
        Scheme.Modules.bigSectionsRestrict_eq_bigSectionsRestrictLE,
        Scheme.Modules.bigSectionsRestrictLE_comp,
        Scheme.Modules.bigSectionsRestrictLE_map]
      exact Scheme.Modules.bigSectionsRestrictLE_congr M (by simp) _ _ _ _ u
    apply (B.bigOpenAddEquiv T W).injective
    have hA := key A s
    have hB := key B (tr V s)
    rw [htr, hA, hB, htr]
    exact hnat (hW W) (hW V)
      (Over.homMk (T.left.homOfLE h) (by simp) :
        Over.mk (W.ι ≫ T.hom) ⟶ Over.mk (V.ι ≫ T.hom))
      (A.bigOpenAddEquiv T V s)
  let θ : (Scheme.Modules.pullback T.hom).obj A ⟶
      (Scheme.Modules.pullback T.hom).obj B :=
    ⟨PresheafOfModules.homMk
      { app W := AddCommGrpCat.ofHom (tr W.unop)
        naturality _ _ i := by
          ext s
          exact hnatU i.unop.le s }
      fun W r s => hsmul W.unop r s⟩
  have hθapp : ∀ (W : T.left.Opens)
      (s : Γ((Scheme.Modules.pullback T.hom).obj A, W)), θ.app W s = tr W s :=
    fun W s => rfl
  have hθtop : θ.app ⊤ t = fam T hT t := by
    apply (B.bigOpenAddEquiv T ⊤).injective
    have e : ∀ (M : S.Modules)
        (x : Γ((Scheme.Modules.pullback T.hom).obj M, ⊤)),
        M.bigPresheaf.map (Over.homMk (⊤ : T.left.Opens).ι (by simp) :
          Over.mk ((⊤ : T.left.Opens).ι ≫ T.hom) ⟶ T).op x =
          M.bigOpenAddEquiv T ⊤ x := by
      intro M x
      rw [Scheme.Modules.bigPresheaf_map_apply,
        Scheme.Modules.bigSectionsRestrict_homMk_ι,
        Scheme.Modules.bigOpenAddEquiv_apply]
      congr 1
      rw [Subsingleton.elim (homOfLE le_top) (𝟙 (⊤ : T.left.Opens)), op_id,
        CategoryTheory.Functor.map_id, AddCommGrpCat.id_apply]
    rw [hθapp, htr, ← e A t, ← e B (fam T hT t),
      Scheme.Modules.bigPresheaf_map_apply, Scheme.Modules.bigPresheaf_map_apply]
    exact hnat (hW ⊤) hT (Over.homMk (⊤ : T.left.Opens).ι (by simp) :
      Over.mk ((⊤ : T.left.Opens).ι ≫ T.hom) ⟶ T) t
  have hθeq : θ = (Scheme.Modules.pullback T.hom).map φ := by
    refine Scheme.Modules.pullback_hom_ext fun U s ↦
      (B.bigOpenAddEquiv T (T.hom ⁻¹ᵁ U)).injective ?_
    rw [hθapp, htr, Scheme.Modules.bigOpenAddEquiv_pullbackSections,
      hnat (hW (T.hom ⁻¹ᵁ U)) (inferInstanceAs (Etale U.ι))
        (Scheme.Modules.bigPreimageHom T U) (A.bigPresheafOpensAddEquiv U s),
      ← hφ U (A.bigPresheafOpensAddEquiv U s),
      Scheme.bigPresheafFunctor_map_app_apply,
      Scheme.Hom.pullbackSections_naturality,
      Scheme.Modules.bigOpenAddEquiv_pullbackSections]
    congr 1
    exact Scheme.Modules.bigPresheafOpensAddEquiv_naturality φ U s
  rw [Scheme.bigPresheafFunctor_map_app_apply, ← hθeq]
  exact hθtop

/-- A Γ-linear family on big sections at a presented family of étale objects
`D i`, natural for `bigSectionsRestrict` along every arrow `D i ⟶ D j`, comes
from a unique morphism `A ⟶ B` matching it at every `D i`. -/
@[blueprint "_private.HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.coefficient_sheaf.chart_sections.0.HodgeAtoms.Stack.coefficientHom_of_indexedFamily"]
theorem coefficientHom_of_indexedFamily {S : Scheme.{u}} {A B : S.Modules}
    {I : Type v} (D : I → Over S) (hD : ∀ i, Etale (D i).hom)
    (hpresent : ∀ (T : Over S), Etale T.hom → ∃ i, D i = T)
    (L : ∀ i, Γ((Scheme.Modules.pullback (D i).hom).obj A, ⊤) →ₗ[Γ((D i).left, ⊤)]
        Γ((Scheme.Modules.pullback (D i).hom).obj B, ⊤))
    (hnat : ∀ {i j} (a : D i ⟶ D j)
      (x : Γ((Scheme.Modules.pullback (D j).hom).obj A, ⊤)),
      L i (Scheme.Modules.bigSectionsRestrict A a x) =
        Scheme.Modules.bigSectionsRestrict B a (L j x)) :
    ∃! φ : A ⟶ B, ∀ i (t : Γ((Scheme.Modules.pullback (D i).hom).obj A, ⊤)),
      ((Scheme.bigPresheafFunctor S).map φ).app (op (D i)) t = L i t := by
  have hfamProp : ∀ (T : Over S) (hT : Etale T.hom),
      ∃ g : Γ((Scheme.Modules.pullback T.hom).obj A, ⊤) →ₗ[Γ(T.left, ⊤)]
          Γ((Scheme.Modules.pullback T.hom).obj B, ⊤),
        ∀ i (a : D i ⟶ T) (x : Γ((Scheme.Modules.pullback T.hom).obj A, ⊤)),
          L i (Scheme.Modules.bigSectionsRestrict A a x) =
            Scheme.Modules.bigSectionsRestrict B a (g x) := by
    intro T hT
    obtain ⟨j, rfl⟩ := hpresent T hT
    exact ⟨L j, fun i a x => hnat a x⟩
  choose fam hfam using hfamProp
  have hfamD : ∀ i (h : Etale (D i).hom)
      (x : Γ((Scheme.Modules.pullback (D i).hom).obj A, ⊤)),
      fam (D i) h x = L i x := by
    intro i h x
    have h1 := hfam (D i) h i (𝟙 (D i)) x
    simp only [Scheme.Modules.bigSectionsRestrict_id] at h1
    exact h1.symm
  have hfamNat : ∀ {T' T : Over S} (hT' : Etale T'.hom) (hT : Etale T.hom)
      (f : T' ⟶ T) (s : Γ((Scheme.Modules.pullback T.hom).obj A, ⊤)),
      fam T' hT' (Scheme.Modules.bigSectionsRestrict A f s) =
        Scheme.Modules.bigSectionsRestrict B f (fam T hT s) := by
    intro T' T hT' hT f s
    obtain ⟨i, rfl⟩ := hpresent T' hT'
    rw [hfamD i hT' (Scheme.Modules.bigSectionsRestrict A f s)]
    exact hfam T hT i f s
  obtain ⟨φ, hφopen, huniq⟩ := coefficientHom_of_etaleFamily fam hfamNat
  refine ⟨φ, ?_, ?_⟩
  · intro i t
    rw [← hfamD i (hD i) t]
    exact coefficientHom_matches_etaleFamily fam hfamNat φ hφopen (D i) (hD i) t
  · intro ψ hψ
    apply huniq
    intro U t
    have hmatch : ∀ (T : Over S) (hT : Etale T.hom)
        (t : Γ((Scheme.Modules.pullback T.hom).obj A, ⊤)),
        ((Scheme.bigPresheafFunctor S).map ψ).app (op T) t = fam T hT t := by
      intro T hT t
      obtain ⟨i, rfl⟩ := hpresent T hT
      rw [hψ i t, hfamD i hT t]
    exact hmatch (Over.mk U.ι) (inferInstanceAs (Etale U.ι)) t

end HodgeAtoms.Stack
