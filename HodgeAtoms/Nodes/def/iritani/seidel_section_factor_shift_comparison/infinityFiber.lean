module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry_public.degenerationGeometry
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.coordinates_and_curve_monomials.blowup_infinity_divisor_eq_comap_snd
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.rigid_atlas.rigid_chart_represents.module_pullback_transport
import HodgeAtoms.Nodes.«def».iritani.master_blowup.api
import TauCeti.AlgebraicGeometry.IdealSheaf.BaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.AffineLineInvolutionNotSeparated

public import TauCeti.AlgebraicGeometry.NormalCone.Basic
public import HodgeAtoms.Nodes.«def».iritani.master_borel_support_charts
import HodgeAtoms.Nodes.«def».iritani.master_fixed_divisor_euler_classes.clause6_value_infinity
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Pullback
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Section
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Restrict
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.hyperplane_powers_nonzero.intersection_number.projective_space_degree.hyperplane_restriction.projective_space_smooth_relative_dimension

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Dual
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Free.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open MonoidalCategory CartesianMonoidalCategory

namespace HodgeAtoms

local notation "P[" S "]" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)

/-- The infinity immersion itself is the scheme-theoretic fiber of the master
projection. This gives the square for pulling the endpoint conormal to X. -/
theorem masterInfinityComponent_isPullback {S : Scheme.{0}}
    (X : Over S) (I : X.left.IdealSheafData)
    {model : Σ T : Grp (Over S), ModObj T.X P[S]} (g : degenerationGeometry X I model) :
    IsPullback g.infinityComponent.left X.hom
      ((masterBlowupBlowdown X I).left ≫ (snd X P[S]).left)
      (scalingActionEndpoint (B := S) (1 : Fin 2)).left := by
  let Z : Over S := Over.mk (I.subschemeι ≫ X.hom)
  let B : Over S := Over.mk (I.blowUpπ ≫ X.hom)
  let components : (X ⨿ B) ⨿ Z ⟶ masterBlowup X I := coprod.desc (coprod.desc g.infinityComponent g.special) g.centerComponent
  have hc : IsClosedImmersion components.left := g.fixed_closed
  have hl {U V : Over S} : IsClosedImmersion (coprod.inl : U ⟶ U ⨿ V).left := by
    have : IsClosedImmersion (coprod.inr : U ⟶ V ⨿ U).left :=
      Stacks.AlgebraicGeometry.left_coprod_inr V U _ inferInstance
        (Stacks.AlgebraicGeometry.isClosedImmersion_coprod_inr _ _)
    have he : (coprod.inl : U ⟶ U ⨿ V) =
        (coprod.inr : U ⟶ V ⨿ U) ≫ (coprod.braiding V U).hom := by
      rw [coprod.braiding_hom, coprod.inr_desc]
    rw [he, Over.comp_left]
    infer_instance
  have hi : IsClosedImmersion g.infinityComponent.left := by
    have : IsClosedImmersion (coprod.inl : X ⟶ X ⨿ B).left := hl
    have : IsClosedImmersion (coprod.inl : X ⨿ B ⟶ (X ⨿ B) ⨿ Z).left := hl
    have he : (coprod.inl : X ⟶ X ⨿ B) ≫
        (coprod.inl : X ⨿ B ⟶ (X ⨿ B) ⨿ Z) ≫ components = g.infinityComponent := by
      exact (congrArg (fun f : X ⨿ B ⟶ masterBlowup X I => (coprod.inl : X ⟶ X ⨿ B) ≫ f)
        (coprod.inl_desc (coprod.desc g.infinityComponent g.special) g.centerComponent)).trans
        (coprod.inl_desc g.infinityComponent g.special)
    rw [← he, Over.comp_left, Over.comp_left]
    infer_instance
  let j := (scalingActionEndpoint (B := S) (1 : Fin 2)).left
  let p := (masterBlowupBlowdown X I).left ≫ (snd X P[S]).left
  have hj : j ≫ ProjectiveSpace.toBase (Fin 2) S = 𝟙 S :=
    Over.w (scalingActionEndpoint (B := S) (1 : Fin 2))
  have : IsSeparated (ProjectiveSpace.toBase (Fin 2) S) :=
    (inferInstance : IsProper (ProjectiveSpace.toBase (Fin 2) S)).1
  have : IsClosedImmersion j := Scheme.Hom.isClosedImmersion_of_comp_eq_id j hj
  have hk : g.infinityComponent.left.ker = j.ker.comap p := by
    rw [← Scheme.Hom.comap_ker_comp_of_isClosedImmersion g.infinityComponent.left
      (eqToHom (masterBlowup_left X I)), blowupInfinityDivisor_eq_comap_snd X I model g]
    dsimp only [p, j]
    rw [masterBlowupBlowdown_left, Category.assoc, Scheme.IdealSheafData.comap_comp _ (eqToHom _)]
  obtain ⟨b, hb⟩ := Stack.exists_isPullback_of_ker_eq_comap g.infinityComponent.left p j hk
  have hp : p ≫ ProjectiveSpace.toBase (Fin 2) S = (masterBlowup X I).hom :=
    Over.w (masterBlowupBlowdown X I ≫ snd X P[S])
  have he : b = X.hom := by
    calc
      b = b ≫ 𝟙 S := (Category.comp_id b).symm
      _ = g.infinityComponent.left ≫ p ≫ ProjectiveSpace.toBase (Fin 2) S := by
        rw [← hj, ← Category.assoc, ← hb.w, Category.assoc]
      _ = X.hom := by rw [hp, Over.w]
  rw [he] at hb
  exact hb

open TauCeti.AlgebraicGeometry
open scoped AlgebraicGeometry

/-- A Cartier divisor pulled back from a scheme with trivial Picard group
on the divisor has trivial conormal, provided the pullback stays Cartier. -/
theorem trivialConormal_of_cartierPullback {X W P S : Scheme.{0}}
    [Subsingleton (LineBundleClass S)] {i : X ⟶ W} [IsClosedImmersion i]
    {p : X ⟶ S} {q : W ⟶ P} {j : S ⟶ P} [IsClosedImmersion j]
    (sq : IsPullback i p q j) (hj : j.ker.IsEffectiveCartier)
    (hq : (j.ker.comap q).IsEffectiveCartier) : Nonempty (i.conormal.obj ≅ 𝟙_ X.Modules) := by
  let L := hj.toInvertibleSheaf
  let K := hq.toInvertibleSheaf
  have he : LineBundleClass.pullback q (LineBundleClass.mk L) = LineBundleClass.mk K :=
    hj.pullback_mk_toInvertibleSheaf hq
  have htr : LineBundleClass.pullback j (LineBundleClass.mk L) = 1 := Subsingleton.elim _ _
  have h : LineBundleClass.mk ((InvertibleSheaf.pullback i).obj K) = 1 := by
    rw [← LineBundleClass.pullback_mk, ← he, LineBundleClass.pullback_comp, sq.w,
      ← LineBundleClass.pullback_comp, htr, LineBundleClass.pullback_one]
  have hobj : ((InvertibleSheaf.pullback i).obj K).obj =
      (Scheme.Modules.pullback i).obj i.ker.sheaf := by
    rw [InvertibleSheaf.pullback_obj_obj, show K.obj = (j.ker.comap q).sheaf from
      hq.toInvertibleSheaf_obj, ← Scheme.IdealSheafData.ker_eq_comap_of_isPullback j sq]
  obtain ⟨e⟩ := LineBundleClass.mk_eq_one_iff.mp h
  exact ⟨i.conormalObjIsoPullbackKer ≪≫ eqToIso hobj.symm ≪≫ e⟩

set_option quotPrecheck false

local notation "S" => Spec (CommRingCat.of ℂ)
local notation "T" => TauCeti.SplitTorus.groupScheme ℂ (Fin 1)
local notation "Pline" => Over.mk (ProjectiveSpace.toBase (Fin 2) S)
local notation "W[" X "," I "]" => masterBlowup X I
local notation "C[" X "," I "]" => masterBlowupCentre X I
local notation "Wbl[" X "," I "]" => Over.mk ((C[X,I]).blowUpπ ≫ (X ⊗ Pline).hom)
local notation "G[" X "," I "]" =>
  degenerationGeometry X I ⟨T, projectiveLineChartAction (k := ℂ) (index := Fin 1)⟩

/-- The underlying conormal line at infinity is trivial. -/
theorem masterInfinityConormalTrivial
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : G[X,I]) (n : ℕ) [SmoothOfRelativeDimension n X.hom]
    [SmoothOfRelativeDimension (n + 1) Wbl[X,I].hom]
    [IsClosedImmersion g.infinityComponent.left] :
    Nonempty (g.infinityComponent.left.conormal.obj ≅ 𝟙_ X.left.Modules) := by
  let j := (scalingActionEndpoint (B := S) (1 : Fin 2)).left
  have hj : j ≫ ProjectiveSpace.toBase (Fin 2) S = 𝟙 S :=
    Over.w (scalingActionEndpoint (B := S) (1 : Fin 2))
  have : IsSeparated (ProjectiveSpace.toBase (Fin 2) S) :=
    (inferInstance : IsProper (ProjectiveSpace.toBase (Fin 2) S)).1
  have : IsClosedImmersion j := Scheme.Hom.isClosedImmersion_of_comp_eq_id j hj
  have : SmoothOfRelativeDimension 1 (ProjectiveSpace.toBase (Fin 2) S) :=
    projective_space_smooth_relative_dimension 1
  have hcart : j.ker.IsEffectiveCartier :=
    Scheme.Hom.isEffectiveCartier_ker_of_comp_eq_id j hj ⊤ (fun _ _ => Set.mem_univ _)
  have : Subsingleton (LineBundleClass S) :=
    LineBundleClass.subsingleton_spec_of_isLocalRing ℂ
  apply trivialConormal_of_cartierPullback (masterInfinityComponent_isPullback X I g) hcart
  rw [masterBlowupBlowdown_left, Category.assoc, Scheme.IdealSheafData.comap_comp _ (eqToHom _)]
  exact (infinityDivisor_isEffectiveCartier X I r hr hcodim g n).comap (eqToHom (masterBlowup_left X I))

/-- The normal bundle at infinity, forgetting the torus action, is free on
one generator. This is the free line used in the weight minus one Euler index. -/
theorem masterInfinityNormalFree
    (X : Over S) [AlgebraicGeometry.IsIntegral X.left] [Smooth X.hom] [IsProjective X.hom]
    (I : X.left.IdealSheafData)
    [AlgebraicGeometry.IsIntegral I.subscheme] [Smooth (I.subschemeι ≫ X.hom)]
    (r : ℕ) (hr : 2 ≤ r)
    (hcodim : ∀ z : I.subscheme, ∃ m : ℕ,
      (m : ℕ∞) = Order.coheight z ∧
      ((m + r : ℕ) : ℕ∞) = Order.coheight (I.subschemeι z))
    (g : G[X,I])
    [IsClosedImmersion g.infinityComponent.left] :
    Nonempty (SheafOfModules.dual g.infinityComponent.left.conormal.obj ≅
      SheafOfModules.free (R := X.left.ringCatSheaf) PUnit) := by
  obtain ⟨d, _, _, _, _, hx, _, _, hw, _⟩ := masterBorelSupportCharts X I r hr hcodim g
  let α : W[X,I] ≅ Wbl[X,I] := masterBlowupIso X I
  have hwbl : SmoothOfRelativeDimension (d + r + 1) Wbl[X,I].hom := by
    have hloc : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{0} (d + r + 1)) :=
      @HasRingHomProperty.instIsZariskiLocalAtSource _ _ inferInstance
    letI : MorphismProperty.RespectsIso (@SmoothOfRelativeDimension (d + r + 1)) :=
      hloc.toRespects
    have he : α.inv.left ≫ W[X,I].hom = Wbl[X,I].hom := Over.w α.inv
    rw [← he]
    exact (MorphismProperty.cancel_left_of_respectsIso
      (@SmoothOfRelativeDimension (d + r + 1)) α.inv.left W[X,I].hom).2 hw
  obtain ⟨e⟩ := masterInfinityConormalTrivial X I r hr hcodim g (d + r)
  let M : X.left.Modules := g.infinityComponent.left.conormal.obj
  let u : SheafOfModules.free (R := X.left.ringCatSheaf) PUnit ≅ 𝟙_ X.left.Modules :=
    TauCeti.SheafOfModules.freePUnitIsoUnit X.left.ringCatSheaf
  have hev := SheafOfModules.isIso_evaluation_dual_of_iso_freePUnit M (u ≪≫ e.symm)
  let ev : M ⊗ SheafOfModules.dual M ≅ 𝟙_ X.left.Modules :=
    @asIso _ _ _ _ _ hev
  exact ⟨(λ_ (SheafOfModules.dual M)).symm ≪≫
    tensorIso e.symm (Iso.refl (SheafOfModules.dual M)) ≪≫ ev ≪≫ u.symm⟩

end HodgeAtoms
