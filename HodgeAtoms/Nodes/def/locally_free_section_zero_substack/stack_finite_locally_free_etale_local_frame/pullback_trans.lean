module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_finite_locally_free_module
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.AlgebraicGeometry.VectorBundle.Functoriality
public import StacksFrontier.AlgebraicGeometry.Descent.EffectiveEpi.QuasicoherentSections
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_trans
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.api.stackFiniteLocallyFree_trans_id
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.api.stackFiniteLocallyFree_trans_comp
import HodgeAtoms.Nodes.«def».vector_bundle_projective_completion_chart_package.stack_carrier_projection_naturality
import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections
import TauCeti.AlgebraicGeometry.Modules.Sheaf
import StacksFrontier.AlgebraicGeometry.Chow.ZeroSchemeBaseChange.PullbackSections

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The carrier identification (identity-slice `pullbackIso` followed by the
identity-pullback comparison) applied after its unfolded inverse composite cancels. -/
theorem stackFiniteLocallyFree_pullback_trans_hom_inv_aux {Y : StackInGroupoids.{u}}
    (F : StackFiniteLocallyFreeModule Y) (z : Y.toSchPseudofunctor.CoGrothendieck)
    (Y₀ : (SheafOfModules.evaluation z.base.ringCatSheaf (op ⊤)).obj (F.pullback z).obj) :
    ((((PresheafOfModules.evaluation _ (op (Over.mk (𝟙 z)))).mapIso (F.pullbackIso z)) ≪≫
      (SheafOfModules.evaluation z.base.ringCatSheaf (op ⊤)).mapIso
        ((Scheme.Modules.pullbackId z.base).app (F.pullback z).obj)).hom.hom
      (((F.pullbackIso z).inv.app (op (Over.mk (𝟙 z))))
        (((Scheme.Modules.pullbackId z.base).inv.app (F.pullback z).obj).val.app (op ⊤)
          Y₀))) = Y₀ := by
  let e : F.carrier.val.obj (op z) ≅
      (SheafOfModules.evaluation z.base.ringCatSheaf (op ⊤)).obj (F.pullback z).obj :=
    ((PresheafOfModules.evaluation _ (op (Over.mk (𝟙 z)))).mapIso (F.pullbackIso z)) ≪≫
      (SheafOfModules.evaluation z.base.ringCatSheaf (op ⊤)).mapIso
        ((Scheme.Modules.pullbackId z.base).app (F.pullback z).obj)
  have key : (e.hom.hom (((F.pullbackIso z).inv.app (op (Over.mk (𝟙 z))))
      (((Scheme.Modules.pullbackId z.base).inv.app (F.pullback z).obj).val.app (op ⊤)
        Y₀))) = Y₀ :=
    Iso.inv_hom_id_apply e Y₀
  exact key

/-- Compatibility of the carrier identification with restriction along a morphism of
test-scheme objects, for the identification built from `F.pullbackIso` at the identity
slice followed by the identity-pullback comparison. -/
theorem stackFiniteLocallyFree_pullback_trans_compat {Y : StackInGroupoids.{u}}
    (F : StackFiniteLocallyFreeModule Y) {x' x : Y.toSchPseudofunctor.CoGrothendieck}
    (φ : x' ⟶ x) (s : F.carrier.val.obj (op x)) :
    ((((PresheafOfModules.evaluation _ (op (Over.mk (𝟙 x')))).mapIso (F.pullbackIso x')) ≪≫
      (SheafOfModules.evaluation x'.base.ringCatSheaf (op ⊤)).mapIso
        ((Scheme.Modules.pullbackId x'.base).app (F.pullback x').obj)).hom.hom
      ((F.carrier.val.map φ.op).hom s)) =
    (((stackFiniteLocallyFree_trans F φ).hom.hom).app ⊤).hom
      (((CategoryTheory.eqToIso
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj φ.base
            (F.pullback x))).inv.app ⊤).hom
        ((Stacks.AlgebraicGeometry.pullbackGlobalSections φ.base (F.pullback x).obj).hom
          ((((PresheafOfModules.evaluation _ (op (Over.mk (𝟙 x)))).mapIso (F.pullbackIso x)) ≪≫
            (SheafOfModules.evaluation x.base.ringCatSheaf (op ⊤)).mapIso
              ((Scheme.Modules.pullbackId x.base).app (F.pullback x).obj)).hom.hom s))) := by
  let e : ∀ z : Y.toSchPseudofunctor.CoGrothendieck,
      F.carrier.val.obj (op z) ≅
        (SheafOfModules.evaluation z.base.ringCatSheaf (op ⊤)).obj (F.pullback z).obj :=
    fun z => (PresheafOfModules.evaluation _ (op (Over.mk (𝟙 z)))).mapIso (F.pullbackIso z) ≪≫
      (SheafOfModules.evaluation z.base.ringCatSheaf (op ⊤)).mapIso
        ((Scheme.Modules.pullbackId z.base).app (F.pullback z).obj)
  show (e x').hom.hom ((F.carrier.val.map φ.op).hom s) =
    (((stackFiniteLocallyFree_trans F φ).hom.hom).app ⊤).hom
      (((CategoryTheory.eqToIso
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj φ.base
            (F.pullback x))).inv.app ⊤).hom
        ((Stacks.AlgebraicGeometry.pullbackGlobalSections φ.base (F.pullback x).obj).hom
          ((e x).hom.hom s)))
  have h := stackFiniteLocallyFree_carrierProjection_naturality F (f := φ.op)
    (s := (e x).hom.hom s)
  have h2 := congrArg (fun t => (e x').hom.hom t) h
  have hc : ((F.pullbackIso x).inv.app (op (Over.mk (𝟙 x))))
      (((Scheme.Modules.pullbackId x.base).inv.app (F.pullback x).obj).val.app (op ⊤)
        ((e x).hom.hom s)) = s :=
    Iso.hom_inv_id_apply (e x) s
  have hc2 : ∀ Y₀ : Γ((F.pullback x').obj, ⊤), (e x').hom.hom
      (((F.pullbackIso x').inv.app (op (Over.mk (𝟙 x'))))
        (((Scheme.Modules.pullbackId x'.base).inv.app (F.pullback x').obj).val.app (op ⊤)
          Y₀)) = Y₀ :=
    fun Y₀ => stackFiniteLocallyFree_pullback_trans_hom_inv_aux F x' Y₀
  erw [hc] at h2
  erw [hc2] at h2
  have hApp : ∀ {T : Scheme.{u}} {M N : T.Modules} (ψ : M ⟶ N) (t : Γ(M, ⊤)),
      ((ψ.app ⊤).hom t) = ψ.val.app (op ⊤) t :=
    fun ψ t => AlgebraicGeometry.Scheme.Modules.Hom.app_apply ψ ⊤ t
  have hEq : ∀ {T : Scheme.{u}} {A B : T.Modules} (hAB : A = B) (t : Γ(B, ⊤)),
      (((CategoryTheory.eqToIso hAB).inv.val.app (op ⊤))) t =
        ((CategoryTheory.eqToHom hAB.symm).val.app (op ⊤)) t :=
    fun hAB t => rfl
  have hPGS : ∀ t : Γ((F.pullback x).obj, ⊤),
      ((Stacks.AlgebraicGeometry.pullbackGlobalSections φ.base (F.pullback x).obj).hom t) =
        φ.base.pullbackSections (F.pullback x).obj ⊤ t :=
    fun t => (congrArg (fun ψ => ψ.hom t)
      (Stacks.AlgebraicGeometry.pullbackGlobalSections_eq_unit φ.base (F.pullback x).obj)).trans
      (AlgebraicGeometry.Scheme.Hom.pullbackSections_apply φ.base (F.pullback x).obj ⊤ t).symm
  have hMap : ∀ t : F.carrier.val.obj (op x),
      ((F.carrier.val.map φ.op).hom t) = (F.carrier.val.map φ.op) t :=
    fun t => rfl
  simp only [hMap]
  erw [hPGS]
  erw [hEq]
  erw [hApp]
  erw [hApp]
  exact h2.symm

/-- The coherent pullback transition isomorphisms for the scheme realizations of a Cartesian
finite locally free module `F`: for every morphism `a` of test-scheme objects, the pullback
of `F.pullback` along `a.base` is isomorphic to `F.pullback` at the source, compatibly with
identities and composition; and the carrier values of `F` are identified with global sections
of the scheme realizations, compatibly with restriction along morphisms via the transitions. -/
@[blueprint "stackFiniteLocallyFree_pullback_trans"]
theorem stackFiniteLocallyFree_pullback_trans {Y : StackInGroupoids.{u}}
    (F : StackFiniteLocallyFreeModule Y) :
    ∃ trans : ∀ {x' x : Y.toSchPseudofunctor.CoGrothendieck} (a : x' ⟶ x),
        (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback a.base).obj (F.pullback x) ≅
          F.pullback x',
      ∃ e : ∀ x : Y.toSchPseudofunctor.CoGrothendieck,
          F.carrier.val.obj (op x) ≅
            (SheafOfModules.evaluation x.base.ringCatSheaf (op ⊤)).obj (F.pullback x).obj,
        (∀ x, trans (𝟙 x) =
          (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackId x.base).app
            (F.pullback x)) ∧
        (∀ {x'' x' x : Y.toSchPseudofunctor.CoGrothendieck} (f : x'' ⟶ x') (g : x' ⟶ x),
          trans (f ≫ g) =
            ((TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullbackComp f.base
                g.base).symm.app (F.pullback x) ≪≫
              (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback f.base).mapIso
                (trans g)) ≪≫ trans f) ∧
        ∀ {x' x : Y.toSchPseudofunctor.CoGrothendieck} (φ : x' ⟶ x)
          (s : F.carrier.val.obj (op x)),
          (e x').hom.hom ((F.carrier.val.map φ.op).hom s) =
            (((trans φ).hom.hom).app ⊤).hom
              (((CategoryTheory.eqToIso
                (TauCeti.AlgebraicGeometry.FiniteLocallyFreeSheaf.pullback_obj_obj φ.base
                  (F.pullback x))).inv.app ⊤).hom
                ((Stacks.AlgebraicGeometry.pullbackGlobalSections φ.base (F.pullback x).obj).hom
                  ((e x).hom.hom s))) := by
  let e : ∀ x : Y.toSchPseudofunctor.CoGrothendieck,
      F.carrier.val.obj (op x) ≅
        (SheafOfModules.evaluation x.base.ringCatSheaf (op ⊤)).obj (F.pullback x).obj :=
    fun x => (PresheafOfModules.evaluation _ (op (Over.mk (𝟙 x)))).mapIso (F.pullbackIso x) ≪≫
      (SheafOfModules.evaluation x.base.ringCatSheaf (op ⊤)).mapIso
        ((Scheme.Modules.pullbackId x.base).app (F.pullback x).obj)
  refine ⟨fun a => stackFiniteLocallyFree_trans F a, e,
    fun x => stackFiniteLocallyFree_trans_id F x,
    fun f g => stackFiniteLocallyFree_trans_comp F f g, ?_⟩
  intro x' x φ s₀
  exact stackFiniteLocallyFree_pullback_trans_compat F φ s₀

end HodgeAtoms.Stack
