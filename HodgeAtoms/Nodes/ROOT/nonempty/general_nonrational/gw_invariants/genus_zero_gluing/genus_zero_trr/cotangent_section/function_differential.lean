module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.stack_section_cotangent_module
public import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_sections
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.Basic.Complex.Basic

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.function_differential.chart
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.function_differential.lift
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.function_differential.derivative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.function_differential.unit
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_scheme_compare
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_differential_square
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.forgetting.cartier_marked_arrow
import HodgeAtoms.Nodes.Concepts.dm_relative_differential_on_square
import HodgeAtoms.Nodes.change.stack_section_cotangent_module.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.def.chow.virtual_localization.induced_normal_cone_embedding_public.schemeStackMapCompIso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.perfect_amplitude.two_term_index_complex.generating
/-! # The differential of a natural function along a section -/

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
local notation "S₀" => Spec (CommRingCat.of ℂ)
/-- The affine line over the complex numbers. -/
local notation "𝔸" => Spec (CommRingCat.of (Polynomial ℂ))
/-- The affine line over the complex numbers, as a scheme over its base. -/
local notation "a₀" => Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))
local notation "dm" => schemeStack_isDeligneMumford
local notation "sm" => HodgeAtoms.schemeStackMap
set_option quotPrecheck false
/-- The value of a map of stacks at an object. -/
local notation "val(" f "," T "," x ")" => (Pseudofunctor.StrongTrans.app f ⟨op T⟩).toFunctor.obj x
/-- An isomorphism of two maps of stacks. -/
local notation "Cell(" X "," Z ";" f "," g ")" => @Iso (StackInGroupoids.toSchPseudofunctor X ⟶
  StackInGroupoids.toSchPseudofunctor Z) Pseudofunctor.StrongTrans.homCategory f g

/-- **The differential of a natural function along a section.** Let `t` be a section of `π : P ⟶ M` and `w` a function
on a natural open part of `P` that contains the section. The differential of `w` along the section is a map from
the structure sheaf to the cotangent module of the section. On a family `p : C ⟶ S` of schemes pulled back from `π`
it is the differential along the section of the function that `w` gives on an open part `N` of `C`. -/
theorem exists_differential_of_natural_function {P M : StackInGroupoids.{0}} (hM : IsDeligneMumford M)
    (hP : IsDeligneMumford P) (s : StackInGroupoids.Hom M (schemeStack S₀)) (π : StackInGroupoids.Hom P M)
    (t : StackInGroupoids.Hom M P) (O : ∀ T : Scheme.{0}, P.toSchPseudofunctor.obj ⟨op T⟩ → T.Opens)
    (w : ∀ (T : Scheme.{0}) (x : P.toSchPseudofunctor.obj ⟨op T⟩), O T x = ⊤ → Γ(T, ⊤))
    (contains : ∀ (T : Scheme.{0}) (m : M.toSchPseudofunctor.obj ⟨op T⟩), O T val(t,T,m) = ⊤)
    (inv : ∀ (T : Scheme.{0}) (x y : P.toSchPseudofunctor.obj ⟨op T⟩), (x ⟶ y) →
      O T x = O T y ∧ ∀ hx hy, w T x hx = w T y hy)
    (nat : ∀ (T V : Scheme.{0}) (f : V ⟶ T) (x : P.toSchPseudofunctor.obj ⟨op T⟩),
      O V ((P.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x) = f ⁻¹ᵁ O T x ∧
        ∀ hx hy, w V ((P.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x) hy = f.appTop (w T x hx)) :
    ∃ f : SheafOfModules.unit (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)) ⟶
        stackSectionCotangentModule hM hP π t,
      ∀ (S C N : Scheme.{0}) (p : C ⟶ S) (q : StackInGroupoids.Hom (schemeStack S) M)
        (v : StackInGroupoids.Hom (schemeStack C) P) (_ : IsTwoCartesian v (sm p) π q) (j : N ⟶ C)
        [IsOpenImmersion j] (σ : S ⟶ N) (_ : Cell(schemeStack S,P;(sm (σ ≫ j)).vcomp v,q.vcomp t)) (a : N ⟶ 𝔸)
        (_ : Cell(schemeStack N,schemeStack S₀;(sm a).vcomp (sm a₀),(sm (j ≫ p)).vcomp (q.vcomp s)))
        (_ : ∃ h : O N val(v,N,⟨⟨j⟩⟩) = ⊤, w N val(v,N,⟨⟨j⟩⟩) h =
          a.appTop ((Scheme.ΓSpecIso (.of (Polynomial ℂ))).inv Polynomial.X)),
        ∃ D, DmRelativeDifferentialOnSections (dm S₀) (dm 𝔸) (dm S) (dm N) (sm a₀) (sm (j ≫ p)) (sm a) D ∧
          Nonempty (Arrow.mk ((dmModulePullback q hM (dm S)).map f) ≅
            Arrow.mk ((dmModulePullback (sm σ) (dm N) (dm S)).map D)) := by
  obtain ⟨A,hA,i,u,r,hi,ff,⟨et⟩,⟨ec⟩,hr,lift⟩ :=
    naturalFunction_openChart hM hP s π t O w contains inv nat
  obtain ⟨dr,hdr,-⟩ := dmRelativeDifferentialOnSquare (dm S₀) (dm 𝔸) hM hA
    (sm a₀) (i.vcomp π) r s (eqToIso hr)
  let Ω := (sheafDifferentialPair (inducedEtaleRingedToposMorphism (sm a₀) (dm S₀) (dm 𝔸)).structureMap).1
  let U := dmModulePullback u hA hM
  let R := dmModulePullback r (dm 𝔸) hA
  have src : Nonempty (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing M.toSchPseudofunctor)) ≅
      U.obj (R.obj Ω)) := by
    obtain ⟨ea⟩ := affineLine_etaleDifferential_unit
    obtain ⟨eu⟩ := modulePullback_unitIso _ _ (inducedEtaleRingedToposMorphism u hA hM)
    obtain ⟨er⟩ := modulePullback_unitIso _ _ (inducedEtaleRingedToposMorphism r (dm 𝔸) hA)
    unfold U R
    rw [dmModulePullback_def, dmModulePullback_def]
    exact ⟨eu ≪≫ (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism u hA hM)).mapIso
      (er ≪≫ (Sheaf.modulePullback _ _ (inducedEtaleRingedToposMorphism r (dm 𝔸) hA)).mapIso ea)⟩
  obtain ⟨e₀⟩ := src
  rw [stackSectionCotangentModule_eq hM hA] at ec
  let f := e₀.hom ≫ U.map dr ≫ ec.inv
  have ef : Arrow.mk f ≅ Arrow.mk (U.map dr) :=
    Arrow.isoMk' _ _ e₀ ec (by simp [f])
  refine ⟨f,?_⟩
  rintro S C N p q v hv j hj σ e a ea ⟨hx,hw⟩
  obtain ⟨y,⟨ey⟩,hy⟩ := lift N _ hx
  obtain ⟨z,⟨η⟩,⟨δ⟩,⟨γ⟩,⟨β⟩⟩ :=
    naturalFunction_familyLift s π t i u r ff et hr p q v hv j σ e a ea y ey (hy.trans hw)
  obtain ⟨dz,hdz,hz⟩ := naturalFunction_chartDerivative hA hP hM π i hi p q v hv j z η δ
  obtain ⟨da,hda,-⟩ := dmRelativeDifferentialOnSquare (dm S₀) (dm 𝔸) (dm S) (dm N)
    (sm a₀) (sm (j ≫ p)) (sm a) (q.vcomp s) ea
  obtain ⟨di,hdi,hdi'⟩ := forgettingCartier_etale_square a₀ a₀ (𝟙 _) (𝟙 _) (by simp)
  have cmp := forgettingCartier_differential_square (dm S) hM (dm S₀) (dm N) hA (dm 𝔸)
    (sm (j ≫ p)) (i.vcomp π) (dm S₀) (dm 𝔸) (sm a₀) (sm a₀)
    (β ≪≫ (schemeStackMapCompIso a (𝟙 _) a (Category.comp_id a)).symm)
    δ (eqToIso hr) hdz hdr hda hdi
  obtain ⟨E⟩ := forgettingCartier_marked_arrow hM hA (dm S) (dm N) u q (sm σ) z γ.symm dr da cmp
  exact ⟨da,hda,⟨(dmModulePullback q hM (dm S)).mapArrow.mapIso ef ≪≫ E⟩⟩

end HodgeAtoms.Stack
