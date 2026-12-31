module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.ranked_quotient_sequence.tensorPow_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf.pullback_iso_mk
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.cobordism_factorization.linearized_coherent_sheaf.variable_maps

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open Scheme.Modules
open scoped MonObj

universe u

namespace HodgeAtoms

/-- Pasting step for the cocycle condition: pushing the tensor-power comparison
for `r ≫ q` left past the three pulled-back linearization maps (using
`hPushStep`) and past the three pullback congruences (using `hCongr`) reduces
both sides, after composing with that comparison, to the tensor power of the
cocycle identity for `E` (hypothesis `hCocE`); cancelling the comparison gives
the cocycle identity for the tensor power of `E`. -/
theorem pullbackTensorPowCocycleAux
    {X GX WW : Scheme.{u}} {a q : GX ⟶ X} {m b r : WW ⟶ GX}
    (E : X.Modules) (d : ℕ)
    {Liso : (pullback a).obj E ≅ (pullback q).obj E}
    {hma : m ≫ a = b ≫ a} {hbq : b ≫ q = r ≫ a} {hmq : m ≫ q = r ≫ q} :
    ∀ (hCocE :
      TauCeti.tensorPowMap
        ((pullbackComp m a).inv.app E ≫
          (pullback m).map Liso.hom ≫
          (pullbackComp m q).hom.app E ≫
          (pullbackCongr hmq).hom.app E) d =
      TauCeti.tensorPowMap
        ((pullbackCongr hma).hom.app E ≫
          (pullbackComp b a).inv.app E ≫
          (pullback b).map Liso.hom ≫
          (pullbackComp b q).hom.app E ≫
          (pullbackCongr hbq).hom.app E ≫
          (pullbackComp r a).inv.app E ≫
          (pullback r).map Liso.hom ≫
          (pullbackComp r q).hom.app E) d)
    (ca : (pullback a).obj (TauCeti.tensorPow E d) ≅
      TauCeti.tensorPow ((pullback a).obj E) d)
    (cq : (pullback q).obj (TauCeti.tensorPow E d) ≅
      TauCeti.tensorPow ((pullback q).obj E) d)
    (hCongr : ∀ {Y Z : Scheme.{u}} {f g : Y ⟶ Z} (h : f = g) (M : Z.Modules),
      (pullbackCongr h).hom.app (TauCeti.tensorPow M d) ≫
        pullbackTensorPowComparison g M d =
      pullbackTensorPowComparison f M d ≫
        TauCeti.tensorPowMap ((pullbackCongr h).hom.app M) d)
    (hPushStep : ∀ {W : Scheme.{u}} (f : W ⟶ GX),
      (pullbackComp f a).inv.app (TauCeti.tensorPow E d) ≫
        (pullback f).map
          (ca.hom ≫ TauCeti.tensorPowMap Liso.hom d ≫ cq.inv) ≫
        (pullbackComp f q).hom.app (TauCeti.tensorPow E d) ≫
        pullbackTensorPowComparison (f ≫ q) E d =
      pullbackTensorPowComparison (f ≫ a) E d ≫
        TauCeti.tensorPowMap
          ((pullbackComp f a).inv.app E ≫
            (pullback f).map Liso.hom ≫
            (pullbackComp f q).hom.app E) d),
    (pullbackComp m a).inv.app (TauCeti.tensorPow E d) ≫
      (pullback m).map
        ((ca ≪≫ TauCeti.tensorPowMapIso Liso d ≪≫ cq.symm).hom) ≫
      (pullbackComp m q).hom.app (TauCeti.tensorPow E d) ≫
      (pullbackCongr hmq).hom.app (TauCeti.tensorPow E d) =
    (pullbackCongr hma).hom.app (TauCeti.tensorPow E d) ≫
      (pullbackComp b a).inv.app (TauCeti.tensorPow E d) ≫
      (pullback b).map
        ((ca ≪≫ TauCeti.tensorPowMapIso Liso d ≪≫ cq.symm).hom) ≫
      (pullbackComp b q).hom.app (TauCeti.tensorPow E d) ≫
      (pullbackCongr hbq).hom.app (TauCeti.tensorPow E d) ≫
      (pullbackComp r a).inv.app (TauCeti.tensorPow E d) ≫
      (pullback r).map
        ((ca ≪≫ TauCeti.tensorPowMapIso Liso d ≪≫ cq.symm).hom) ≫
      (pullbackComp r q).hom.app (TauCeti.tensorPow E d) := by
  intro hCocE ca cq hCongr hPushStep
  simp only [Iso.trans_hom, TauCeti.tensorPowMapIso_hom, Iso.symm_hom]
  have hL :
      (pullbackComp m a).inv.app (TauCeti.tensorPow E d) ≫
        (pullback m).map
          (ca.hom ≫ TauCeti.tensorPowMap Liso.hom d ≫ cq.inv) ≫
        (pullbackComp m q).hom.app (TauCeti.tensorPow E d) ≫
        (pullbackCongr hmq).hom.app (TauCeti.tensorPow E d) ≫
        pullbackTensorPowComparison (r ≫ q) E d =
      pullbackTensorPowComparison (m ≫ a) E d ≫
        TauCeti.tensorPowMap
          ((pullbackComp m a).inv.app E ≫
            (pullback m).map Liso.hom ≫
            (pullbackComp m q).hom.app E ≫
            (pullbackCongr hmq).hom.app E) d := by
    rw [hCongr hmq E, reassoc_of% hPushStep m]
    simp only [← TauCeti.tensorPowMap_comp, Category.assoc]
  have hR :
      (pullbackCongr hma).hom.app (TauCeti.tensorPow E d) ≫
        (pullbackComp b a).inv.app (TauCeti.tensorPow E d) ≫
        (pullback b).map
          (ca.hom ≫ TauCeti.tensorPowMap Liso.hom d ≫ cq.inv) ≫
        (pullbackComp b q).hom.app (TauCeti.tensorPow E d) ≫
        (pullbackCongr hbq).hom.app (TauCeti.tensorPow E d) ≫
        (pullbackComp r a).inv.app (TauCeti.tensorPow E d) ≫
        (pullback r).map
          (ca.hom ≫ TauCeti.tensorPowMap Liso.hom d ≫ cq.inv) ≫
        (pullbackComp r q).hom.app (TauCeti.tensorPow E d) ≫
        pullbackTensorPowComparison (r ≫ q) E d =
      pullbackTensorPowComparison (m ≫ a) E d ≫
        TauCeti.tensorPowMap
          ((pullbackCongr hma).hom.app E ≫
            (pullbackComp b a).inv.app E ≫
            (pullback b).map Liso.hom ≫
            (pullbackComp b q).hom.app E ≫
            (pullbackCongr hbq).hom.app E ≫
            (pullbackComp r a).inv.app E ≫
            (pullback r).map Liso.hom ≫
            (pullbackComp r q).hom.app E) d := by
    rw [hPushStep r, reassoc_of% hCongr hbq E, reassoc_of% hPushStep b,
      reassoc_of% hCongr hma E]
    simp only [← TauCeti.tensorPowMap_comp, Category.assoc]
  have hBoth := hL.trans
    ((congrArg
      (fun t => pullbackTensorPowComparison (m ≫ a) E d ≫ t)
      hCocE).trans hR.symm)
  exact (cancel_mono (pullbackTensorPowComparison (r ≫ q) E d)).mp hBoth

/-- Push step: the tensor-power pullback comparison for `f ≫ q` pushes left
past a pulled-back linearization composite, by the comparison composition law
and naturality. Generic over schemes and maps. -/
theorem pullbackTensorPowPushStep
    {X GX : Scheme.{u}} {a q : GX ⟶ X} (E : X.Modules) (d : ℕ)
    {Liso : (pullback a).obj E ≅ (pullback q).obj E} :
    let ca : (pullback a).obj (TauCeti.tensorPow E d) ≅
        TauCeti.tensorPow ((pullback a).obj E) d :=
      asIso (pullbackTensorPowComparison a E d)
    let cq : (pullback q).obj (TauCeti.tensorPow E d) ≅
        TauCeti.tensorPow ((pullback q).obj E) d :=
      asIso (pullbackTensorPowComparison q E d)
    ∀ {W : Scheme.{u}} (f : W ⟶ GX),
      (pullbackComp f a).inv.app (TauCeti.tensorPow E d) ≫
        (pullback f).map (ca.hom ≫ TauCeti.tensorPowMap Liso.hom d ≫ cq.inv) ≫
        (pullbackComp f q).hom.app (TauCeti.tensorPow E d) ≫
        pullbackTensorPowComparison (f ≫ q) E d =
      pullbackTensorPowComparison (f ≫ a) E d ≫
        TauCeti.tensorPowMap
          ((pullbackComp f a).inv.app E ≫
            (pullback f).map Liso.hom ≫
            (pullbackComp f q).hom.app E) d := by
  intro ca cq W f
  have hCompHom : ∀ {W Y Z : Scheme.{u}} (f : W ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules),
      (pullback f).map (asIso (pullbackTensorPowComparison g M d)).inv ≫
        (pullbackComp f g).hom.app (TauCeti.tensorPow M d) ≫
        pullbackTensorPowComparison (f ≫ g) M d =
      pullbackTensorPowComparison f ((pullback g).obj M) d ≫
        TauCeti.tensorPowMap ((pullbackComp f g).hom.app M) d := by
    intro W Y Z f g M
    have : IsIso (TauCeti.tensorPowMap ((pullbackComp f g).inv.app M) d) := by
      refine ⟨⟨TauCeti.tensorPowMap ((pullbackComp f g).hom.app M) d, ?_, ?_⟩⟩
      · rw [← TauCeti.tensorPowMap_comp, Iso.inv_hom_id_app, TauCeti.tensorPowMap_id]
      · rw [← TauCeti.tensorPowMap_comp, Iso.hom_inv_id_app, TauCeti.tensorPowMap_id]
    rw [← cancel_mono (TauCeti.tensorPowMap ((pullbackComp f g).inv.app M) d)]
    simp only [Category.assoc, asIso_inv, ← pullbackTensorPowComparison_comp f g M d,
      Iso.hom_inv_id_app_assoc, Category.id_comp,
      ← TauCeti.tensorPowMap_comp, Iso.hom_inv_id_app, TauCeti.tensorPowMap_id,
      Category.comp_id, CategoryTheory.Functor.comp_obj]
    rw [← CategoryTheory.Functor.map_comp_assoc, IsIso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]
  rw [hCompHom f q E]
  have hNat :
      (pullback f).map (TauCeti.tensorPowMap Liso.hom d) ≫
        pullbackTensorPowComparison f ((pullback q).obj E) d =
      pullbackTensorPowComparison f ((pullback a).obj E) d ≫
        TauCeti.tensorPowMap ((pullback f).map Liso.hom) d :=
    pullbackTensorPowComparison_natural f Liso.hom d
  rw [reassoc_of% hNat]
  have hlhs :
      (pullbackComp f a).inv.app (TauCeti.tensorPow E d) ≫
        (pullback f).map ca.hom ≫
        pullbackTensorPowComparison f ((pullback a).obj E) d =
      pullbackTensorPowComparison (f ≫ a) E d ≫
        TauCeti.tensorPowMap ((pullbackComp f a).inv.app E) d :=
    pullbackTensorPowComparison_comp f a E d
  rw [reassoc_of% hlhs]
  simp only [← TauCeti.tensorPowMap_comp, Category.assoc]

/-- Pass the cocycle for a module to its tensor power using the canonical
pullback comparisons. Keep the three maps into the action space arbitrary. -/
theorem pullbackTensorPowCocycleApply
    {X GX WW : Scheme.{u}} {a q : GX ⟶ X} {m b r : WW ⟶ GX}
    (hma : m ≫ a = b ≫ a) (hbq : b ≫ q = r ≫ a) (hmq : m ≫ q = r ≫ q)
    (E : X.Modules) (d : ℕ)
    (Liso : (pullback a).obj E ≅ (pullback q).obj E)
    (hE :
      (pullbackComp m a).inv.app E ≫
        (pullback m).map Liso.hom ≫
        (pullbackComp m q).hom.app E ≫
        (pullbackCongr hmq).hom.app E =
      (pullbackCongr hma).hom.app E ≫
        (pullbackComp b a).inv.app E ≫
        (pullback b).map Liso.hom ≫
        (pullbackComp b q).hom.app E ≫
        (pullbackCongr hbq).hom.app E ≫
        (pullbackComp r a).inv.app E ≫
        (pullback r).map Liso.hom ≫
        (pullbackComp r q).hom.app E) :
    let ca : (pullback a).obj (TauCeti.tensorPow E d) ≅
        TauCeti.tensorPow ((pullback a).obj E) d :=
      asIso (pullbackTensorPowComparison a E d)
    let cq : (pullback q).obj (TauCeti.tensorPow E d) ≅
        TauCeti.tensorPow ((pullback q).obj E) d :=
      asIso (pullbackTensorPowComparison q E d)
    ∀ (_hCongr : ∀ {Y Z : Scheme.{u}} {f g : Y ⟶ Z} (h : f = g) (M : Z.Modules),
      (pullbackCongr h).hom.app (TauCeti.tensorPow M d) ≫
        pullbackTensorPowComparison g M d =
      pullbackTensorPowComparison f M d ≫
        TauCeti.tensorPowMap ((pullbackCongr h).hom.app M) d),
    (pullbackComp m a).inv.app (TauCeti.tensorPow E d) ≫
      (pullback m).map
        ((ca ≪≫ TauCeti.tensorPowMapIso Liso d ≪≫ cq.symm).hom) ≫
      (pullbackComp m q).hom.app (TauCeti.tensorPow E d) ≫
      (pullbackCongr hmq).hom.app (TauCeti.tensorPow E d) =
    (pullbackCongr hma).hom.app (TauCeti.tensorPow E d) ≫
      (pullbackComp b a).inv.app (TauCeti.tensorPow E d) ≫
      (pullback b).map
        ((ca ≪≫ TauCeti.tensorPowMapIso Liso d ≪≫ cq.symm).hom) ≫
      (pullbackComp b q).hom.app (TauCeti.tensorPow E d) ≫
      (pullbackCongr hbq).hom.app (TauCeti.tensorPow E d) ≫
      (pullbackComp r a).inv.app (TauCeti.tensorPow E d) ≫
      (pullback r).map
        ((ca ≪≫ TauCeti.tensorPowMapIso Liso d ≪≫ cq.symm).hom) ≫
      (pullbackComp r q).hom.app (TauCeti.tensorPow E d) := by
  intro ca cq hCongr
  exact @pullbackTensorPowCocycleAux X GX WW a q m b r E d Liso hma hbq hmq
    (congrArg (fun φ => TauCeti.tensorPowMap φ d) hE) ca cq hCongr
    (@pullbackTensorPowPushStep X GX a q E d Liso)

/-- The tensor power of a pullback isomorphism trivial along a common section
remains trivial there under the canonical comparisons. -/
theorem pullbackTensorPowUnitApply
    {X GX : Scheme.{u}} {a q : GX ⟶ X} {u : X ⟶ GX}
    (hua : u ≫ a = 𝟙 X) (huq : u ≫ q = 𝟙 X)
    (E : X.Modules) (d : ℕ)
    (Liso : (pullback a).obj E ≅ (pullback q).obj E)
    (hunit :
      (pullbackId X).inv.app E ≫
        (pullbackCongr hua.symm).hom.app E ≫
        (pullbackComp u a).inv.app E ≫
        (pullback u).map Liso.hom ≫
        (pullbackComp u q).hom.app E ≫
        (pullbackCongr huq).hom.app E ≫
        (pullbackId X).hom.app E = 𝟙 E) :
    let ca : (pullback a).obj (TauCeti.tensorPow E d) ≅
        TauCeti.tensorPow ((pullback a).obj E) d :=
      asIso (pullbackTensorPowComparison a E d)
    let cq : (pullback q).obj (TauCeti.tensorPow E d) ≅
        TauCeti.tensorPow ((pullback q).obj E) d :=
      asIso (pullbackTensorPowComparison q E d)
    ∀ (_hCongr : ∀ {Y Z : Scheme.{u}} {f g : Y ⟶ Z} (h : f = g) (M : Z.Modules),
      (pullbackCongr h).hom.app (TauCeti.tensorPow M d) ≫
        pullbackTensorPowComparison g M d =
      pullbackTensorPowComparison f M d ≫
        TauCeti.tensorPowMap ((pullbackCongr h).hom.app M) d),
    (pullbackId X).inv.app (TauCeti.tensorPow E d) ≫
      (pullbackCongr hua.symm).hom.app (TauCeti.tensorPow E d) ≫
      (pullbackComp u a).inv.app (TauCeti.tensorPow E d) ≫
      (pullback u).map
        ((ca ≪≫ TauCeti.tensorPowMapIso Liso d ≪≫ cq.symm).hom) ≫
      (pullbackComp u q).hom.app (TauCeti.tensorPow E d) ≫
      (pullbackCongr huq).hom.app (TauCeti.tensorPow E d) ≫
      (pullbackId X).hom.app (TauCeti.tensorPow E d) = 𝟙 (TauCeti.tensorPow E d) := by
  intro ca cq hCongr
  simp only [Iso.trans_hom, TauCeti.tensorPowMapIso_hom, Iso.symm_hom]
  have hPushStep : ∀ {W : Scheme.{u}} (f : W ⟶ GX),
      (pullbackComp f a).inv.app (TauCeti.tensorPow E d) ≫
        (pullback f).map
          (ca.hom ≫ TauCeti.tensorPowMap Liso.hom d ≫ cq.inv) ≫
        (pullbackComp f q).hom.app (TauCeti.tensorPow E d) ≫
        pullbackTensorPowComparison (f ≫ q) E d =
      pullbackTensorPowComparison (f ≫ a) E d ≫
        TauCeti.tensorPowMap
          ((pullbackComp f a).inv.app E ≫
            (pullback f).map Liso.hom ≫
            (pullbackComp f q).hom.app E) d :=
    @pullbackTensorPowPushStep X GX a q E d Liso
  have hIdHom : (pullbackId X).hom.app (TauCeti.tensorPow E d) =
      pullbackTensorPowComparison (𝟙 X) E d ≫
        TauCeti.tensorPowMap ((pullbackId X).hom.app E) d :=
    (pullbackTensorPowComparison_id_hom E d).symm
  have hStep :
      (pullbackId X).inv.app (TauCeti.tensorPow E d) ≫
        (pullbackCongr hua.symm).hom.app (TauCeti.tensorPow E d) ≫
        (pullbackComp u a).inv.app (TauCeti.tensorPow E d) ≫
        (pullback u).map
          (ca.hom ≫ TauCeti.tensorPowMap Liso.hom d ≫ cq.inv) ≫
        (pullbackComp u q).hom.app (TauCeti.tensorPow E d) ≫
        (pullbackCongr huq).hom.app (TauCeti.tensorPow E d) ≫
        (pullbackId X).hom.app (TauCeti.tensorPow E d) =
      TauCeti.tensorPowMap
        ((pullbackId X).inv.app E ≫
          (pullbackCongr hua.symm).hom.app E ≫
          (pullbackComp u a).inv.app E ≫
          (pullback u).map Liso.hom ≫
          (pullbackComp u q).hom.app E ≫
          (pullbackCongr huq).hom.app E ≫
          (pullbackId X).hom.app E) d := by
    rw [hIdHom, reassoc_of% hCongr huq E, reassoc_of% hPushStep u,
      reassoc_of% hCongr hua.symm E, reassoc_of% pullbackTensorPowComparison_id_inv E d]
    simp only [← TauCeti.tensorPowMap_comp, Category.assoc]
  exact hStep.trans
    ((congrArg (fun φ => TauCeti.tensorPowMap φ d) hunit).trans
      (TauCeti.tensorPowMap_id E d))

/-- The pullback tensor-power comparison is compatible with pullback along
equal morphisms. -/
theorem pullbackTensorPowComparison_congr {Y Z : Scheme.{u}} {f g : Y ⟶ Z} (h : f = g)
    (M : Z.Modules) (d : ℕ) :
    (pullbackCongr h).hom.app (TauCeti.tensorPow M d) ≫
      pullbackTensorPowComparison g M d =
    pullbackTensorPowComparison f M d ≫
      TauCeti.tensorPowMap ((pullbackCongr h).hom.app M) d := by
  subst h
  have h1 : (pullbackCongr (rfl : f = f)).hom.app M = 𝟙 _ := by
    simp [pullbackCongr]
  have h2 : (pullbackCongr (rfl : f = f)).hom.app (TauCeti.tensorPow M d) = 𝟙 _ := by
    simp [pullbackCongr]
  rw [h1, h2, TauCeti.tensorPowMap_id, Category.id_comp]
  exact (Category.comp_id _).symm

/-- The unit law for the tensor-power linearization isomorphism over variable
action maps. -/
theorem tensorPowLinearization_unitLaw
    {X GX : Scheme.{u}} {a q : GX ⟶ X} {u : X ⟶ GX}
    (hua : u ≫ a = 𝟙 X) (huq : u ≫ q = 𝟙 X)
    (E : X.Modules) (d : ℕ)
    (Liso : (pullback a).obj E ≅ (pullback q).obj E)
    (hunit :
      (pullbackId X).inv.app E ≫
        (pullbackCongr hua.symm).hom.app E ≫
        (pullbackComp u a).inv.app E ≫
        (pullback u).map Liso.hom ≫
        (pullbackComp u q).hom.app E ≫
        (pullbackCongr huq).hom.app E ≫
        (pullbackId X).hom.app E = 𝟙 E) :
    (pullbackId X).inv.app (TauCeti.tensorPow E d) ≫
      (pullbackCongr hua.symm).hom.app (TauCeti.tensorPow E d) ≫
      (pullbackComp u a).inv.app (TauCeti.tensorPow E d) ≫
      (pullback u).map
        (((asIso (pullbackTensorPowComparison a E d)) ≪≫
          TauCeti.tensorPowMapIso Liso d ≪≫
          (asIso (pullbackTensorPowComparison q E d)).symm).hom) ≫
      (pullbackComp u q).hom.app (TauCeti.tensorPow E d) ≫
      (pullbackCongr huq).hom.app (TauCeti.tensorPow E d) ≫
      (pullbackId X).hom.app (TauCeti.tensorPow E d) = 𝟙 (TauCeti.tensorPow E d) :=
  pullbackTensorPowUnitApply hua huq E d Liso hunit
    (fun h M => pullbackTensorPowComparison_congr h M d)

/-- The cocycle law for the tensor-power linearization isomorphism over
variable action maps. -/
theorem tensorPowLinearization_cocycleLaw
    {X GX WW : Scheme.{u}} {a q : GX ⟶ X} {m b r : WW ⟶ GX}
    (hma : m ≫ a = b ≫ a) (hbq : b ≫ q = r ≫ a) (hmq : m ≫ q = r ≫ q)
    (E : X.Modules) (d : ℕ)
    (Liso : (pullback a).obj E ≅ (pullback q).obj E)
    (hE :
      (pullbackComp m a).inv.app E ≫
        (pullback m).map Liso.hom ≫
        (pullbackComp m q).hom.app E ≫
        (pullbackCongr hmq).hom.app E =
      (pullbackCongr hma).hom.app E ≫
        (pullbackComp b a).inv.app E ≫
        (pullback b).map Liso.hom ≫
        (pullbackComp b q).hom.app E ≫
        (pullbackCongr hbq).hom.app E ≫
        (pullbackComp r a).inv.app E ≫
        (pullback r).map Liso.hom ≫
        (pullbackComp r q).hom.app E) :
    (pullbackComp m a).inv.app (TauCeti.tensorPow E d) ≫
      (pullback m).map
        (((asIso (pullbackTensorPowComparison a E d)) ≪≫
          TauCeti.tensorPowMapIso Liso d ≪≫
          (asIso (pullbackTensorPowComparison q E d)).symm).hom) ≫
      (pullbackComp m q).hom.app (TauCeti.tensorPow E d) ≫
      (pullbackCongr hmq).hom.app (TauCeti.tensorPow E d) =
    (pullbackCongr hma).hom.app (TauCeti.tensorPow E d) ≫
      (pullbackComp b a).inv.app (TauCeti.tensorPow E d) ≫
      (pullback b).map
        (((asIso (pullbackTensorPowComparison a E d)) ≪≫
          TauCeti.tensorPowMapIso Liso d ≪≫
          (asIso (pullbackTensorPowComparison q E d)).symm).hom) ≫
      (pullbackComp b q).hom.app (TauCeti.tensorPow E d) ≫
      (pullbackCongr hbq).hom.app (TauCeti.tensorPow E d) ≫
      (pullbackComp r a).inv.app (TauCeti.tensorPow E d) ≫
      (pullback r).map
        (((asIso (pullbackTensorPowComparison a E d)) ≪≫
          TauCeti.tensorPowMapIso Liso d ≪≫
          (asIso (pullbackTensorPowComparison q E d)).symm).hom) ≫
      (pullbackComp r q).hom.app (TauCeti.tensorPow E d) :=
  pullbackTensorPowCocycleApply hma hbq hmq E d Liso hE
    (fun h M => pullbackTensorPowComparison_congr h M d)


/-- The isomorphism between two pullbacks of a tensor power induced by an isomorphism between the
pullbacks of the module. -/
noncomputable def tensorPowPullbackIso {X GX : Scheme.{u}} (a q : GX ⟶ X) (E : X.Modules) (d : ℕ)
    (φ : (pullback a).obj E ≅ (pullback q).obj E) :
    (pullback a).obj (TauCeti.tensorPow E d) ≅ (pullback q).obj (TauCeti.tensorPow E d) :=
  asIso (pullbackTensorPowComparison a E d) ≪≫ TauCeti.tensorPowMapIso φ d ≪≫
    (asIso (pullbackTensorPowComparison q E d)).symm

/-- A linearization of `E` induces one of each coherent tensor power of `E`, whose isomorphism is
the tensor power of the given one. -/
theorem tensorPowLinearization_exists
    {S : Scheme} {G : Over S} [GrpObj G] {X : Scheme} (p : X ⟶ S) [ModObj G (Over.mk p)]
    (E : X.Modules) (L : CoherentLinearizationGeneral (G := G) p E) (d : ℕ)
    (hcoh : SheafOfModules.IsCoherent (TauCeti.tensorPow E d)) :
    ∃ L₂ : CoherentLinearizationGeneral (G := G) p (TauCeti.tensorPow E d),
      L₂.pullbackIso = tensorPowPullbackIso
        ((Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)))
        ((Over.forget S).map (snd G (Over.mk p))) E d L.pullbackIso := by
  obtain ⟨a, ha⟩ : ∃ a, a = (Over.forget S).map (ModObj.smul (M := G) (X := Over.mk p)) :=
    ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = (Over.forget S).map (snd G (Over.mk p)) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (Over.forget S).map
    ((λ_ (Over.mk p)).inv ≫ (η[G] ▷ (Over.mk p))) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = (Over.forget S).map (μ[G] ▷ (Over.mk p)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = (Over.forget S).map
    ((α_ G G (Over.mk p)).hom ≫ (G ◁ ModObj.smul (M := G) (X := Over.mk p))) := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = (Over.forget S).map
    ((α_ G G (Over.mk p)).hom ≫ snd G (G ⊗ (Over.mk p))) := ⟨_, rfl⟩
  have h1 : (η[G] ▷ Over.mk p) ≫ ModObj.smul (M := G) (X := Over.mk p) =
      (λ_ (Over.mk p)).hom := ModObj.one_smul_self (M := G) (Over.mk p)
  have h2 : (μ[G] ▷ Over.mk p) ≫ ModObj.smul (M := G) (X := Over.mk p) =
      (α_ G G (Over.mk p)).hom ≫ (G ◁ ModObj.smul (M := G) (X := Over.mk p)) ≫
        ModObj.smul (M := G) (X := Over.mk p) := ModObj.mul_smul_self (M := G) (Over.mk p)
  have hua : u ≫ a = 𝟙 X := by
    rw [hu, ha, ← Functor.map_comp, Category.assoc, h1, Iso.inv_hom_id]
    exact (Over.forget S).map_id _
  have huq : u ≫ q = 𝟙 X := by
    rw [hu, hq, ← Functor.map_comp, Category.assoc, whiskerRight_snd, leftUnitor_inv_snd]
    exact (Over.forget S).map_id _
  have hma : m ≫ a = b ≫ a := by
    rw [hm, hb, ha, ← Functor.map_comp, ← Functor.map_comp, h2, Category.assoc]
  have hbq : b ≫ q = r ≫ a := by
    rw [hb, hq, hr, ha, ← Functor.map_comp, ← Functor.map_comp, Category.assoc, Category.assoc,
      whiskerLeft_snd]
  have hmq : m ≫ q = r ≫ q := by
    rw [hm, hq, hr, ← Functor.map_comp, ← Functor.map_comp, Category.assoc, whiskerRight_snd,
      associator_hom_snd_snd]
  obtain ⟨φ, hφ, hunit, hcoc⟩ := CoherentLinearizationGeneral.laws_of_eq p
    ha hq hu hm hb hr hua huq hma hbq hmq L
  obtain ⟨L₂, hL₂⟩ := CoherentLinearizationGeneral.exists_of_laws p
    ha hq hu hm hb hr hua huq hma hbq hmq hcoh (tensorPowPullbackIso a q E d φ)
    (tensorPowLinearization_unitLaw hua huq E d φ hunit)
    (tensorPowLinearization_cocycleLaw hma hbq hmq E d φ hcoc)
  refine ⟨L₂, ?_⟩
  obtain ⟨ψ, hψ, h⟩ := hL₂
    (fun a q θ => ∃ ψ : (pullback a).obj E ≅ (pullback q).obj E,
      HEq ψ L.pullbackIso ∧ θ = tensorPowPullbackIso a q E d ψ)
    ⟨φ, hφ (fun _ _ ψ => HEq ψ L.pullbackIso) HEq.rfl, rfl⟩
  rw [h, eq_of_heq hψ]

end HodgeAtoms
