module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Scheme
public import TauCeti.AlgebraicGeometry.Modules.GlobalSections
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Monoidal.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf.invariant_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf.variable_maps
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Stability
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.split_weight
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.equivariant_exceptional_hyperplane_identity.equivariant_exceptional_normal_line.split_variable

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory Scheme.Modules
open scoped AlgebraicGeometry MonObj MonoidalCategory

namespace HodgeAtoms

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => Grp.X (TauCeti.SplitTorus.groupScheme ℂ (Fin 1))
local notation "pback" => Scheme.Modules.pullback

/-- First final intertwining equation for the split linearization, transferred
from the variable-maps linearization through the predicate of the invariant
pullback comparison along the inclusions. -/
theorem splitLinearizationFinalN
    {X : Scheme} (pθ : X ⟶ S) [ModObj T (Over.mk pθ)]
    {Z : Scheme} (θ : X ⟶ Z)
    (hbase : (ModObj.smul (M := T) (X := Over.mk pθ)).left ≫ θ =
      (snd T (Over.mk pθ)).left ≫ θ)
    {N : Z.Modules}
    {a q : (Over.forget S).obj (T ⊗ Over.mk pθ) ⟶ (Over.forget S).obj (Over.mk pθ)}
    {φN : (pback a).obj ((pback θ).obj N) ≅ (pback q).obj ((pback θ).obj N)}
    {Φ : (pback a).obj ((pback θ).obj (N ⊞ 𝟙_ Z.Modules)) ≅
      (pback q).obj ((pback θ).obj (N ⊞ 𝟙_ Z.Modules))}
    (hΦN : (pback a).map ((pback θ).map (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules)) ≫ Φ.hom =
      φN.hom ≫ (pback q).map ((pback θ).map (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules)))
    (hφN : ∀ h : a ≫ θ = q ≫ θ, φN.hom =
      (pullbackComp a θ).hom.app N ≫ (pullbackCongr h).hom.app N ≫
        (pullbackComp q θ).inv.app N)
    (linE : CoherentLinearizationGeneral (G := T) pθ ((pback θ).obj (N ⊞ 𝟙_ Z.Modules)))
    (hlinEtrans : ∀ C : (∀ a q : (Over.forget S).obj (T ⊗ Over.mk pθ) ⟶
        (Over.forget S).obj (Over.mk pθ),
      ((pback a).obj ((pback θ).obj (N ⊞ 𝟙_ Z.Modules)) ≅
        (pback q).obj ((pback θ).obj (N ⊞ 𝟙_ Z.Modules))) → Prop),
      C a q Φ →
      C ((Over.forget S).map (ModObj.smul (M := T) (X := Over.mk pθ)))
        ((Over.forget S).map (snd T (Over.mk pθ))) linE.pullbackIso) :
    (pback (ModObj.smul (M := T) (X := Over.mk pθ)).left).map
        ((pback θ).map (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules)) ≫ linE.pullbackIso.hom =
      ((pullbackComp (ModObj.smul (M := T) (X := Over.mk pθ)).left θ) ≪≫
        (pullbackCongr hbase) ≪≫
        (pullbackComp (snd T (Over.mk pθ)).left θ).symm).hom.app N ≫
      (pback (snd T (Over.mk pθ)).left).map
        ((pback θ).map (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules)) := by
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
  exact hlinEtrans (C := fun a' q' e => ∀ h : a' ≫ θ = q' ≫ θ,
    (pback a').map ((pback θ).map (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules)) ≫ e.hom =
      ((pullbackComp a' θ).hom.app N ≫ (pullbackCongr h).hom.app N ≫
        (pullbackComp q' θ).inv.app N) ≫
        (pback q').map ((pback θ).map (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules)))
    (by intro h; rw [hΦN, hφN h]) hbase

/-- Second final intertwining equation for the split linearization, transferred
from the variable-maps linearization through the predicate of the invariant
pullback comparison along the unit inclusion with its weight scalar. -/
theorem splitLinearizationFinalO
    {X : Scheme} (pθ : X ⟶ S) [ModObj T (Over.mk pθ)]
    {Z : Scheme} (θ : X ⟶ Z)
    (hbase : (ModObj.smul (M := T) (X := Over.mk pθ)).left ≫ θ =
      (snd T (Over.mk pθ)).left ≫ θ)
    {N : Z.Modules}
    {a q : (Over.forget S).obj (T ⊗ Over.mk pθ) ⟶ (Over.forget S).obj (Over.mk pθ)}
    {φO : (pback a).obj ((pback θ).obj (𝟙_ Z.Modules)) ≅
      (pback q).obj ((pback θ).obj (𝟙_ Z.Modules))}
    {Φ : (pback a).obj ((pback θ).obj (N ⊞ 𝟙_ Z.Modules)) ≅
      (pback q).obj ((pback θ).obj (N ⊞ 𝟙_ Z.Modules))}
    (w : Γ((T ⊗ Over.mk pθ).left, ⊤))
    (hΦO : (pback a).map ((pback θ).map (biprod.inr : (𝟙_ Z.Modules) ⟶ N ⊞ 𝟙_ Z.Modules)) ≫
        Φ.hom =
      φO.hom ≫ globalSectionsSmul ((pback q).obj ((pback θ).obj (𝟙_ Z.Modules))) w ≫
        (pback q).map ((pback θ).map (biprod.inr : (𝟙_ Z.Modules) ⟶ N ⊞ 𝟙_ Z.Modules)))
    (hφO : ∀ h : a ≫ θ = q ≫ θ, φO.hom =
      (pullbackComp a θ).hom.app (𝟙_ Z.Modules) ≫
        (pullbackCongr h).hom.app (𝟙_ Z.Modules) ≫
        (pullbackComp q θ).inv.app (𝟙_ Z.Modules))
    (linE : CoherentLinearizationGeneral (G := T) pθ ((pback θ).obj (N ⊞ 𝟙_ Z.Modules)))
    (hlinEtrans : ∀ C : (∀ a q : (Over.forget S).obj (T ⊗ Over.mk pθ) ⟶
        (Over.forget S).obj (Over.mk pθ),
      ((pback a).obj ((pback θ).obj (N ⊞ 𝟙_ Z.Modules)) ≅
        (pback q).obj ((pback θ).obj (N ⊞ 𝟙_ Z.Modules))) → Prop),
      C a q Φ →
      C ((Over.forget S).map (ModObj.smul (M := T) (X := Over.mk pθ)))
        ((Over.forget S).map (snd T (Over.mk pθ))) linE.pullbackIso) :
    (pback (ModObj.smul (M := T) (X := Over.mk pθ)).left).map
        ((pback θ).map (biprod.inr : (𝟙_ Z.Modules) ⟶ N ⊞ 𝟙_ Z.Modules)) ≫
      linE.pullbackIso.hom =
      ((pullbackComp (ModObj.smul (M := T) (X := Over.mk pθ)).left θ) ≪≫
        (pullbackCongr hbase) ≪≫
        (pullbackComp (snd T (Over.mk pθ)).left θ).symm).hom.app (𝟙_ Z.Modules) ≫
      globalSectionsSmul
        ((pback (snd T (Over.mk pθ)).left).obj ((pback θ).obj (𝟙_ Z.Modules))) w ≫
      (pback (snd T (Over.mk pθ)).left).map
        ((pback θ).map (biprod.inr : (𝟙_ Z.Modules) ⟶ N ⊞ 𝟙_ Z.Modules)) := by
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app]
  exact hlinEtrans (C := fun a' q' e => ∀ h : a' ≫ θ = q' ≫ θ,
    (pback a').map ((pback θ).map (biprod.inr : (𝟙_ Z.Modules) ⟶ N ⊞ 𝟙_ Z.Modules)) ≫ e.hom =
      ((pullbackComp a' θ).hom.app (𝟙_ Z.Modules) ≫
        (pullbackCongr h).hom.app (𝟙_ Z.Modules) ≫
        (pullbackComp q' θ).inv.app (𝟙_ Z.Modules)) ≫
        globalSectionsSmul ((pback q').obj ((pback θ).obj (𝟙_ Z.Modules))) w ≫
        (pback q').map ((pback θ).map (biprod.inr : (𝟙_ Z.Modules) ⟶ N ⊞ 𝟙_ Z.Modules)))
    (by intro h; rw [hΦO, hφO h]) hbase

/-- The pullback of `N` plus the unit sheaf along an invariant map carries a
coherent torus linearization: on the `N` summand the pullback isomorphism is the
invariant-pullback comparison, and on the unit summand it is that comparison
followed by multiplication by the inverse weight character. Precisely,
precomposing with the pullback of the inclusion of `N` (resp. of the unit summand)
gives the comparison on `N` (resp. on the unit summand followed by the
inverse-character scalar) followed by the pullback of the inclusion. -/
@[blueprint "split_linearization"]
theorem splitLinearization
    {X : Scheme} (pθ : X ⟶ S) [ModObj T (Over.mk pθ)]
    {Z : Scheme} (θ : X ⟶ Z)
    (hbase : (ModObj.smul (M := T) (X := Over.mk pθ)).left ≫ θ =
      (snd T (Over.mk pθ)).left ≫ θ)
    {N : Z.Modules}
    (hE : SheafOfModules.IsCoherent ((pback θ).obj (N ⊞ 𝟙_ Z.Modules))) :
    ∃ linE : CoherentLinearizationGeneral (G := T) pθ ((pback θ).obj (N ⊞ 𝟙_ Z.Modules)),
      (pback (ModObj.smul (M := T) (X := Over.mk pθ)).left).map
          ((pback θ).map (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules)) ≫ linE.pullbackIso.hom =
        ((pullbackComp (ModObj.smul (M := T) (X := Over.mk pθ)).left θ) ≪≫
          (pullbackCongr hbase) ≪≫
          (pullbackComp (snd T (Over.mk pθ)).left θ).symm).hom.app N ≫
        (pback (snd T (Over.mk pθ)).left).map
          ((pback θ).map (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules)) ∧
      (pback (ModObj.smul (M := T) (X := Over.mk pθ)).left).map
          ((pback θ).map (biprod.inr : (𝟙_ Z.Modules) ⟶ N ⊞ 𝟙_ Z.Modules)) ≫
        linE.pullbackIso.hom =
        ((pullbackComp (ModObj.smul (M := T) (X := Over.mk pθ)).left θ) ≪≫
          (pullbackCongr hbase) ≪≫
          (pullbackComp (snd T (Over.mk pθ)).left θ).symm).hom.app (𝟙_ Z.Modules) ≫
        globalSectionsSmul
          ((pback (snd T (Over.mk pθ)).left).obj ((pback θ).obj (𝟙_ Z.Modules)))
          ((fst T (Over.mk pθ)).left.appTop
            ((eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
                (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop
              ((Scheme.ΓSpecIso (CommRingCat.of
                  (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv
                (MonoidAlgebra.single
                  (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (-1 : ℤ))) (1 : ℂ))))) ≫
        (pback (snd T (Over.mk pθ)).left).map
          ((pback θ).map (biprod.inr : (𝟙_ Z.Modules) ⟶ N ⊞ 𝟙_ Z.Modules)) := by
  have hjNpN : (pback θ).map (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules) ≫
      (pback θ).map (biprod.fst : N ⊞ 𝟙_ Z.Modules ⟶ N) = 𝟙 ((pback θ).obj N) := by
    rw [← Functor.map_comp, biprod.inl_fst, CategoryTheory.Functor.map_id]
  have hjOpO : (pback θ).map (biprod.inr : (𝟙_ Z.Modules) ⟶ N ⊞ 𝟙_ Z.Modules) ≫
      (pback θ).map (biprod.snd : N ⊞ 𝟙_ Z.Modules ⟶ 𝟙_ Z.Modules) =
        𝟙 ((pback θ).obj (𝟙_ Z.Modules)) := by
    rw [← Functor.map_comp, biprod.inr_snd, CategoryTheory.Functor.map_id]
  have hsplitEpiN : IsSplitEpi ((pback θ).map (biprod.fst : N ⊞ 𝟙_ Z.Modules ⟶ N)) :=
    IsSplitEpi.mk' ⟨(pback θ).map (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules), hjNpN⟩
  have hsplitEpiO : IsSplitEpi ((pback θ).map (biprod.snd : N ⊞ 𝟙_ Z.Modules ⟶ 𝟙_ Z.Modules)) :=
    IsSplitEpi.mk' ⟨(pback θ).map (biprod.inr : (𝟙_ Z.Modules) ⟶ N ⊞ 𝟙_ Z.Modules), hjOpO⟩
  have hsplitMonoN : IsSplitMono ((pback θ).map (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules)) :=
    IsSplitMono.mk' ⟨(pback θ).map (biprod.fst : N ⊞ 𝟙_ Z.Modules ⟶ N), hjNpN⟩
  have hsplitMonoO : IsSplitMono ((pback θ).map (biprod.inr : (𝟙_ Z.Modules) ⟶ N ⊞ 𝟙_ Z.Modules)) :=
    IsSplitMono.mk' ⟨(pback θ).map (biprod.snd : N ⊞ 𝟙_ Z.Modules ⟶ 𝟙_ Z.Modules), hjOpO⟩
  have hftN : ((pback θ).obj N).IsFiniteType :=
    @SheafOfModules.IsFiniteType.of_epi _ _ _ _ _ _ _ _ _
      ((pback θ).map (biprod.fst : N ⊞ 𝟙_ Z.Modules ⟶ N))
      (IsSplitEpi.epi (hf := hsplitEpiN)) hE.isFiniteType
  have hftO : ((pback θ).obj (𝟙_ Z.Modules)).IsFiniteType :=
    @SheafOfModules.IsFiniteType.of_epi _ _ _ _ _ _ _ _ _
      ((pback θ).map (biprod.snd : N ⊞ 𝟙_ Z.Modules ⟶ 𝟙_ Z.Modules))
      (IsSplitEpi.epi (hf := hsplitEpiO)) hE.isFiniteType
  have hNcoh : ((pback θ).obj N).IsCoherent :=
    @SheafOfModules.IsCoherent.of_mono _ _ _ _ _ _
      ((pback θ).map (biprod.inl : N ⟶ N ⊞ 𝟙_ Z.Modules))
      (IsSplitMono.mono (hf := hsplitMonoN)) hftN hE
  have hOcoh : ((pback θ).obj (𝟙_ Z.Modules)).IsCoherent :=
    @SheafOfModules.IsCoherent.of_mono _ _ _ _ _ _
      ((pback θ).map (biprod.inr : (𝟙_ Z.Modules) ⟶ N ⊞ 𝟙_ Z.Modules))
      (IsSplitMono.mono (hf := hsplitMonoO)) hftO hE
  obtain ⟨linN, hlinN⟩ :=
    CoherentLinearizationGeneral.exists_ofInvariant pθ θ hbase N hNcoh
  obtain ⟨linO, hlinO⟩ :=
    CoherentLinearizationGeneral.exists_ofInvariant pθ θ hbase (𝟙_ Z.Modules) hOcoh
  obtain ⟨a, ha⟩ : ∃ a, a = (Over.forget S).map (ModObj.smul (M := T) (X := Over.mk pθ)) :=
    ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (Over.forget S).map (snd T (Over.mk pθ)) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (Over.forget S).map ((λ_ (Over.mk pθ)).inv ≫ (η[T] ▷ Over.mk pθ)) :=
    ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (Over.forget S).map (μ[T] ▷ (Over.mk pθ)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (Over.forget S).map
      ((α_ T T (Over.mk pθ)).hom ≫ (T ◁ ModObj.smul (M := T) (X := Over.mk pθ))) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (Over.forget S).map
      ((α_ T T (Over.mk pθ)).hom ≫ snd T (T ⊗ Over.mk pθ)) := ⟨_, rfl⟩
  have hua : u ≫ a = 𝟙 X := by
    rw [ha, hu]
    change ((((λ_ (Over.mk pθ)).inv ≫ (η[T] ▷ Over.mk pθ)) ≫
        ModObj.smul (M := T) (X := Over.mk pθ)).left) = 𝟙 X
    rw [Category.assoc, ModObj.one_smul_self, Iso.inv_hom_id]
    rfl
  have huq : u ≫ q = 𝟙 X := by
    rw [hq, hu]
    change ((((λ_ (Over.mk pθ)).inv ≫ (η[T] ▷ Over.mk pθ)) ≫
      snd T (Over.mk pθ)).left) = 𝟙 X
    rw [Category.assoc, whiskerRight_snd, leftUnitor_inv_snd]
    rfl
  have hma : m ≫ a = b ≫ a := by
    rw [ha, hm, hb]
    change ((μ[T] ▷ Over.mk pθ) ≫ ModObj.smul (M := T) (X := Over.mk pθ)).left =
      (((α_ T T (Over.mk pθ)).hom ≫ (T ◁ ModObj.smul (M := T) (X := Over.mk pθ))) ≫
        ModObj.smul (M := T) (X := Over.mk pθ)).left
    rw [ModObj.mul_smul_self, Category.assoc]
  have hbq : b ≫ q = r ≫ a := by
    rw [ha, hq, hb, hr]
    change (((α_ T T (Over.mk pθ)).hom ≫ (T ◁ ModObj.smul (M := T) (X := Over.mk pθ))) ≫
      snd T (Over.mk pθ)).left =
      (((α_ T T (Over.mk pθ)).hom ≫ snd T (T ⊗ Over.mk pθ)) ≫
        ModObj.smul (M := T) (X := Over.mk pθ)).left
    simp only [Category.assoc, whiskerLeft_snd]
  have hmq : m ≫ q = r ≫ q := by
    rw [hq, hm, hr]
    change ((μ[T] ▷ Over.mk pθ) ≫ snd T (Over.mk pθ)).left =
      (((α_ T T (Over.mk pθ)).hom ≫ snd T (T ⊗ Over.mk pθ)) ≫
        snd T (Over.mk pθ)).left
    simp only [Category.assoc, whiskerRight_snd, associator_hom_snd_snd]
  obtain ⟨φN, hφNtrans, hunitN, hcocN⟩ :=
    CoherentLinearizationGeneral.laws_of_eq pθ ha hq hu hm hb hr hua huq hma hbq hmq linN
  obtain ⟨φO, hφOtrans, hunitO, hcocO⟩ :=
    CoherentLinearizationGeneral.laws_of_eq pθ ha hq hu hm hb hr hua huq hma hbq hmq linO
  have hφN : ∀ h : a ≫ θ = q ≫ θ, φN.hom =
      (pullbackComp a θ).hom.app N ≫ (pullbackCongr h).hom.app N ≫
        (pullbackComp q θ).inv.app N := by
    refine hφNtrans (C := fun a' q' e => ∀ h : a' ≫ θ = q' ≫ θ, e.hom =
      (pullbackComp a' θ).hom.app N ≫ (pullbackCongr h).hom.app N ≫
        (pullbackComp q' θ).inv.app N) ?_
    intro h
    exact hlinN
  have hφO : ∀ h : a ≫ θ = q ≫ θ, φO.hom =
      (pullbackComp a θ).hom.app (𝟙_ Z.Modules) ≫
        (pullbackCongr h).hom.app (𝟙_ Z.Modules) ≫
        (pullbackComp q θ).inv.app (𝟙_ Z.Modules) := by
    refine hφOtrans (C := fun a' q' e => ∀ h : a' ≫ θ = q' ≫ θ, e.hom =
      (pullbackComp a' θ).hom.app (𝟙_ Z.Modules) ≫
        (pullbackCongr h).hom.app (𝟙_ Z.Modules) ≫
        (pullbackComp q' θ).inv.app (𝟙_ Z.Modules)) ?_
    intro h
    exact hlinO
  set invCharacter : Γ((T).left, ⊤) :=
    (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
        (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of
          (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv
        (MonoidAlgebra.single
          (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (-1 : ℤ))) (1 : ℂ))) with hinvChardef
  set charOne : Γ((T).left, ⊤) :=
    (eqToHom (TauCeti.DiagonalizableGroup.groupScheme_X_left ℂ
        (TauCeti.SplitTorus.characterGroup (Fin 1)))).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of
          (MonoidAlgebra ℂ (Multiplicative (Fin 1 →₀ ℤ))))).inv
        (MonoidAlgebra.single
          (Multiplicative.ofAdd (Finsupp.single (0 : Fin 1) (1 : ℤ))) (1 : ℂ))) with hcharOnedef
  set w : Γ((T ⊗ Over.mk pθ).left, ⊤) := (fst T (Over.mk pθ)).left.appTop invCharacter with hwdef
  set w' : Γ((T ⊗ Over.mk pθ).left, ⊤) := (fst T (Over.mk pθ)).left.appTop charOne with hw'def
  have hcast : ∀ {A B : Scheme} (h : A = B) (x y : Γ(B, ⊤)),
      (eqToHom h).appTop (x * y) = (eqToHom h).appTop x * (eqToHom h).appTop y := by
    intro A B h x y
    cases h
    simp
  have hw'w : w' * w = 1 := by
    have hF0 : charOne * invCharacter = 1 := by
      rw [hcharOnedef, hinvChardef, ← hcast, ← map_mul, MonoidAlgebra.single_mul_single]
      simp [← MonoidAlgebra.one_def]
    rw [hw'def, hwdef, ← map_mul, hF0]
    exact map_one _
  have hu_w : u.appTop w = 1 := by
    rw [hu, hwdef]
    exact splitUnitInvWeight pθ
  have hm_w : m.appTop w = r.appTop w * b.appTop w := by
    rw [hm, hr, hb, hwdef]
    exact splitWeightMul pθ
  obtain ⟨Φ, hΦN, hΦO, hunitΦ, hcocΦ⟩ := splitVariableIso hua huq hma hbq hmq φN φO
    hunitN hcocN hunitO hcocO w w' hu_w hm_w hw'w
  obtain ⟨linE, hlinEtrans⟩ := CoherentLinearizationGeneral.exists_of_laws pθ ha hq hu hm hb hr
    hua huq hma hbq hmq hE Φ hunitΦ hcocΦ
  exact ⟨linE, splitLinearizationFinalN pθ θ hbase hΦN hφN linE hlinEtrans,
    splitLinearizationFinalO pθ θ hbase w hΦO hφO linE hlinEtrans⟩

end HodgeAtoms
