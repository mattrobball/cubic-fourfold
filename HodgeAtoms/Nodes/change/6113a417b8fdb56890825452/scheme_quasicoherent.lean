module

public meta import HodgeAtoms.Blueprint.Attr
import all TauCeti.AlgebraicGeometry.Modules.Differentials.Basic
import all TauCeti.AlgebraicGeometry.Modules.Differentials.Restriction
import TauCeti.AlgebraicGeometry.Modules.Differentials.Quasicoherent
import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.Restriction
import Hironaka.Scheme.BlowUp.Glue.Global
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».sheaf_pullback_local_predicate
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.universal_stable_map_curve_relative_differential_sheaf_public.sheafDifferentialPair_universal
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».construction_public.schemeDifferentialPair
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
import Mathlib.Algebra.Homology.ComplexShape
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

universe u

namespace HodgeAtoms

section SchemeQuasicoherentHelpers

open TopologicalSpace

variable {V W : Scheme.{u}} (p : V ⟶ W) {W' : W.Opens} (hW' : IsAffineOpen W')

private noncomputable def chartMap : (p ⁻¹ᵁ W').toScheme ⟶ Spec (CommRingCat.of Γ(W, W')) :=
  AlgebraicGeometry.restrictToSpec p ⟨W', hW'⟩

private theorem chartMap_fac : chartMap p hW' ≫ hW'.fromSpec = (p ⁻¹ᵁ W').ι ≫ p := by
  show AlgebraicGeometry.restrictToSpec p ⟨W', hW'⟩ ≫ hW'.fromSpec = (p ⁻¹ᵁ W').ι ≫ p
  rw [← AlgebraicGeometry.IsAffineOpen.isoSpec_inv_ι hW', ← Category.assoc]
  exact AlgebraicGeometry.restrictToSpec_isoSpec_inv_ι p ⟨W', hW'⟩

@[instance_reducible] private noncomputable def chartOver :
    (p ⁻¹ᵁ W').toScheme.Over (Spec (.of Γ(W, W'))) :=
  ⟨chartMap p hW'⟩


private theorem chartMap_isOver :
    letI := chartOver p hW'
    (chartMap p hW').IsOver (Spec (.of Γ(W, W'))) := by
  let := chartOver p hW'
  constructor
  change chartMap p hW' ≫ Spec.map (CommRingCat.ofHom (algebraMap Γ(W, W') Γ(W, W'))) = chartMap p hW'
  rw [Algebra.algebraMap_self]
  erw [CommRingCat.ofHom_id, Spec.map_id]
  exact Category.comp_id _

private theorem chart_d_vanish (O : (Spec (CommRingCat.of Γ(W, W'))).Opens)
    (x : Γ(Spec (CommRingCat.of Γ(W, W')), O)) :
    letI := chartOver p hW'
    ((p ⁻¹ᵁ W').toScheme.universalDerivation Γ(W, W')).d ((chartMap p hW').app O x) = 0 := by
  let := chartOver p hW'
  have := chartMap_isOver p hW'
  let δ := pushforwardDerivation Γ(W, W') (chartMap p hW')
    ((p ⁻¹ᵁ W').toScheme.universalDerivation Γ(W, W'))
  let M := (Scheme.Modules.pushforward (chartMap p hW')).obj
    ((p ⁻¹ᵁ W').toScheme.relativeDifferentials Γ(W, W'))
  let z : M.Derivation Γ(W, W') :=
    { d := 0
      d_mul := by intros; simp
      d_map := by intros; exact (map_zero _).symm
      d_app := by intros; simp }
  have hδ : δ = z := by
    refine Scheme.Modules.Derivation.Spec_ext (R := Γ(W, W')) (A := CommRingCat.of Γ(W, W')) ?_
    intro a
    have h1 := δ.d_app (X := op ⊤) a
    rw [Scheme.baseRingToStructurePresheaf_Spec_app_apply] at h1
    simpa [z] using h1
  have := congrArg (fun d : M.Derivation Γ(W, W') => d.d (X := op O) x) hδ
  exact this


private theorem chart_d_vanish' (W'' : W.Opens) (g : Γ(W, W'')) :
    letI := chartOver p hW'
    ((p ⁻¹ᵁ W').toScheme.universalDerivation Γ(W, W')).d
      ((p ⁻¹ᵁ W').ι.app (p ⁻¹ᵁ W'') (p.app W'' g)) = 0 := by
  let := chartOver p hW'
  have h := Scheme.Hom.congr_app (chartMap_fac p hW').symm W''
  have h2 : (p ⁻¹ᵁ W').ι.app (p ⁻¹ᵁ W'') (p.app W'' g) =
      ((p ⁻¹ᵁ W').ι ≫ p).app W'' g := rfl
  obtain ⟨e, he⟩ : ∃ e, ((p ⁻¹ᵁ W').ι ≫ p).app W'' g = (p ⁻¹ᵁ W').toScheme.presheaf.map e
      ((chartMap p hW').app _ (hW'.fromSpec.app W'' g)) := ⟨_, by rw [h]; rfl⟩
  rw [h2, he]
  erw [(Scheme.universalDerivation Γ(W, W') (p ⁻¹ᵁ W').toScheme).d_map e]
  rw [chart_d_vanish p hW', map_zero]
  rfl


private noncomputable def invImMap :
    ((TopCat.Sheaf.pullback CommRingCat.{u} p.base).obj W.sheaf) ⟶ V.sheaf :=
  ((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} p.base).homEquiv
      W.sheaf V.sheaf).symm ⟨p.c⟩

private noncomputable def ddV (T : V.Opens) (a : Γ(V, T)) :=
  letI := chartOver p hW'
  ((p ⁻¹ᵁ W').toScheme.universalDerivation Γ(W, W')).d ((p ⁻¹ᵁ W').ι.app T a)

private theorem ddV_map {T T' : (Opens V)ᵒᵖ} (i : T ⟶ T') (a : Γ(V, T.unop)) :
    letI := chartOver p hW'
    ddV p hW' T'.unop (V.presheaf.map i a) =
      ((Scheme.Modules.pushforward (p ⁻¹ᵁ W').ι).obj
        ((p ⁻¹ᵁ W').toScheme.relativeDifferentials Γ(W, W'))).val.map i (ddV p hW' T.unop a) := by
  let := chartOver p hW'
  let dU := (p ⁻¹ᵁ W').toScheme.universalDerivation Γ(W, W')
  change dU.d ((p ⁻¹ᵁ W').ι.app T'.unop (V.presheaf.map i a)) = _
  rw [← ConcreteCategory.comp_apply, (p ⁻¹ᵁ W').ι.naturality i, ConcreteCategory.comp_apply,
    dU.d_map]
  rfl

private theorem ddV_invIm (T : (Opens V)ᵒᵖ)
    (s : ((TopCat.Sheaf.pullback CommRingCat.{u} p.base).obj W.sheaf).obj.obj T) :
    ddV p hW' T.unop ((invImMap p).hom.app T s) = 0 := by
  let := chartOver p hW'
  let dU := (p ⁻¹ᵁ W').toScheme.universalDerivation Γ(W, W')
  refine HodgeAtoms.spec_kTrick_proj V.sheaf (fun T a => ddV p hW' T.unop a = 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_ p.base W.sheaf
    ⟨p.c⟩ ?_ T s
  · intro T
    simp [ddV]
  · intro T
    simp [ddV]
  · intro T a b ha hb
    simp only [ddV] at *
    rw [map_add, map_add, ha, hb, add_zero]
  · intro T a ha
    simp only [ddV] at *
    rw [map_neg, map_neg, ha, neg_zero]
  · intro T a b ha hb
    simp only [ddV] at *
    rw [map_mul, dU.d_mul, ha, hb, smul_zero, smul_zero, add_zero]
  · intro T T' i a ha
    refine (ddV_map p hW' i a).trans ?_
    rw [ha]
    exact map_zero _
  · intro ι U s hs
    let M := (Scheme.Modules.pushforward (p ⁻¹ᵁ W').ι).obj
        ((p ⁻¹ᵁ W').toScheme.relativeDifferentials Γ(W, W'))
    let Fs : TopCat.Sheaf AddCommGrpCat.{u} V := ⟨M.val.presheaf, M.isSheaf⟩
    refine Fs.eq_of_locally_eq U _ 0 (fun i => ?_)
    change M.val.map _ (ddV p hW' _ s) = M.val.map _ 0
    rw [map_zero]
    exact (ddV_map p hW' (Opens.leISup U i).op s).symm.trans (hs i)
  · intro T g
    exact chart_d_vanish' p hW' T.unop g


private theorem invImMap_unit (W'' : W.Opens) (g : Γ(W, W'')) :
    (invImMap p).hom.app (op (p ⁻¹ᵁ W''))
      (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} p.base).unit.app W.sheaf).hom.app
        (op W'') g) = p.app W'' g := by
  have := (TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} p.base).homEquiv_unit
    (X := W.sheaf) (Y := V.sheaf) (invImMap p)
  rw [invImMap, Equiv.apply_symm_apply] at this
  have h2 := congrArg (fun f => f.hom.app (op W'') g) this
  exact h2.symm

private theorem dOm_kill (W'' : W.Opens) (T : V.Opens) (h : T ≤ p ⁻¹ᵁ W'') (g : Γ(W, W'')) :
    (schemeDifferentialPair p).2.d (X := op T) (V.presheaf.map (homOfLE h).op (p.app W'' g)) = 0 := by
  erw [(schemeDifferentialPair p).2.d_map]
  rw [← invImMap_unit p W'' g]
  erw [(schemeDifferentialPair p).2.d_app]
  exact map_zero _

private theorem baseRing_chart (T : (p ⁻¹ᵁ W').toScheme.Opens) :
    letI := chartOver p hW'
    ((p ⁻¹ᵁ W').toScheme.baseRingToStructurePresheaf Γ(W, W')).app (op T) =
      p.app W' ≫ (p ⁻¹ᵁ W').ι.appLE (p ⁻¹ᵁ W') T (by simp) := by
  let := chartOver p hW'
  have aux : ∀ (f g : (p ⁻¹ᵁ W').toScheme ⟶ W) (h : f = g) (e : T ≤ f ⁻¹ᵁ W'),
      f.appLE W' T e = g.appLE W' T (h ▸ e) := by
    intros f g h e
    subst h
    rfl
  refine Eq.trans ?_ (Scheme.Hom.comp_appLE (p ⁻¹ᵁ W').ι p W' T _)
  refine Eq.trans ?_ (aux _ _ (chartMap_fac p hW') ?_)
  · rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, Scheme.Hom.comp_appLE,
      IsAffineOpen.fromSpec_app_self, Category.assoc]
    congr 1
    exact (Scheme.Hom.map_appLE (chartMap p hW') _ _).symm
  · rw [chartMap_fac]
    intro x _
    exact x.2

private noncomputable def dInv :
    letI := chartOver p hW'
    (((show V.Modules from (schemeDifferentialPair p).1)).restrict (p ⁻¹ᵁ W').ι).Derivation
      Γ(W, W') :=
  letI := chartOver p hW'
  let d := (schemeDifferentialPair p).2
  { d {U} := d.d.comp ((p ⁻¹ᵁ W').ι.appIso U.unop).inv.hom.toAddMonoidHom
    d_mul a b := by
      change d.d (((p ⁻¹ᵁ W').ι.appIso _).inv (a * b)) =
        ((p ⁻¹ᵁ W').ι.appIso _).inv a • d.d (((p ⁻¹ᵁ W').ι.appIso _).inv b) +
        ((p ⁻¹ᵁ W').ι.appIso _).inv b • d.d (((p ⁻¹ᵁ W').ι.appIso _).inv a)
      rw [map_mul, d.d_mul]
    d_map {U V'} i a := by
      change d.d (((p ⁻¹ᵁ W').ι.appIso V'.unop).inv ((p ⁻¹ᵁ W').toScheme.presheaf.map i a)) =
        (schemeDifferentialPair p).1.val.map ((p ⁻¹ᵁ W').ι.opensFunctor.map i.unop).op
          (d.d (((p ⁻¹ᵁ W').ι.appIso U.unop).inv a))
      rw [← ConcreteCategory.comp_apply, (p ⁻¹ᵁ W').ι.appIso_inv_naturality i,
        ConcreteCategory.comp_apply]
      erw [d.d_map]
      rfl
    d_app {T} r := by
      change d.d (((p ⁻¹ᵁ W').ι.appIso T.unop).inv
        (((p ⁻¹ᵁ W').toScheme.baseRingToStructurePresheaf Γ(W, W')).app T r)) = 0
      rw [baseRing_chart p hW', CommRingCat.comp_apply]
      have : (p ⁻¹ᵁ W').ι.appLE (p ⁻¹ᵁ W') T.unop (by simp) =
          V.presheaf.map (homOfLE (Scheme.Opens.ι_image_le _ _)).op ≫
            ((p ⁻¹ᵁ W').ι.appIso T.unop).hom := by
        rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
      rw [this, CommRingCat.comp_apply, Iso.hom_inv_id_apply]
      exact dOm_kill p W' _ _ r }


/-- The differential sheaf of `p`, as a module on `V`. -/
private noncomputable abbrev OmV : V.Modules := (schemeDifferentialPair p).1

private theorem OmV_hom_ext {M : V.Modules} {f g : OmV p ⟶ M}
    (h : ∀ (T : V.Opensᵒᵖ) (a : V.presheaf.obj T),
      f.val.app T ((schemeDifferentialPair p).2.d a) =
        g.val.app T ((schemeDifferentialPair p).2.d a)) : f = g := by
  refine (sheafDifferentialPair_universal (invImMap p) M).1 ?_
  ext T a
  exact h T a

private noncomputable def dPush :
    letI := chartOver p hW'
    PresheafOfModulesOfCommRing.Derivation'
      ((show SheafOfModules (TauCeti.SheafOfModules.ringCatSheaf V.sheaf) from
        (Scheme.Modules.pushforward (p ⁻¹ᵁ W').ι).obj
          ((p ⁻¹ᵁ W').toScheme.relativeDifferentials Γ(W, W'))).val) (invImMap p).hom :=
  letI := chartOver p hW'
  let d := (p ⁻¹ᵁ W').toScheme.universalDerivation Γ(W, W')
  let f := (p ⁻¹ᵁ W').ι
  { d {U} := d.d.comp (f.app U.unop).hom.toAddMonoidHom
    d_mul a b := by
      change d.d (f.app _ (a * b)) = f.app _ a • d.d (f.app _ b) + f.app _ b • d.d (f.app _ a)
      rw [map_mul, d.d_mul]
    d_map {U V'} i a := by
      change d.d (f.app V'.unop (V.presheaf.map i a)) =
        ((p ⁻¹ᵁ W').toScheme.relativeDifferentials Γ(W, W')).val.map
          ((TopologicalSpace.Opens.map f.base).map i.unop).op (d.d (f.app U.unop a))
      rw [← ConcreteCategory.comp_apply, f.naturality i, ConcreteCategory.comp_apply, d.d_map]
    d_app {T} s := ddV_invIm p hW' T s }

private noncomputable def phiV :
    letI := chartOver p hW'
    OmV p ⟶ (Scheme.Modules.pushforward (p ⁻¹ᵁ W').ι).obj
      ((p ⁻¹ᵁ W').toScheme.relativeDifferentials Γ(W, W')) :=
  letI := chartOver p hW'
  (Equiv.ofBijective _ (sheafDifferentialPair_universal (invImMap p) _)).symm (dPush p hW')

private theorem phiV_d (T : V.Opensᵒᵖ) (a : V.presheaf.obj T) :
    letI := chartOver p hW'
    (phiV p hW').val.app T ((schemeDifferentialPair p).2.d a) =
      ((p ⁻¹ᵁ W').toScheme.universalDerivation Γ(W, W')).d ((p ⁻¹ᵁ W').ι.app T.unop a) := by
  let := chartOver p hW'
  exact congrArg (fun D => D.d a)
    (Equiv.ofBijective_apply_symm_apply _ (sheafDifferentialPair_universal (invImMap p) _)
      (dPush p hW'))

private noncomputable def homU :
    letI := chartOver p hW'
    (OmV p).restrict (p ⁻¹ᵁ W').ι ⟶ (p ⁻¹ᵁ W').toScheme.relativeDifferentials Γ(W, W') :=
  letI := chartOver p hW'
  ((Scheme.Modules.restrictAdjunction (p ⁻¹ᵁ W').ι).homEquiv _ _).symm (phiV p hW')

private noncomputable def invU :
    letI := chartOver p hW'
    (p ⁻¹ᵁ W').toScheme.relativeDifferentials Γ(W, W') ⟶ (OmV p).restrict (p ⁻¹ᵁ W').ι :=
  letI := chartOver p hW'
  ((p ⁻¹ᵁ W').toScheme.relativeDifferentialsHomEquiv Γ(W, W') _).symm (dInv p hW')

private theorem invU_app_d (T : (p ⁻¹ᵁ W').toScheme.Opens) (a : Γ((p ⁻¹ᵁ W').toScheme, T)) :
    letI := chartOver p hW'
    (invU p hW').app T (((p ⁻¹ᵁ W').toScheme.universalDerivation Γ(W, W')).d a) =
      (schemeDifferentialPair p).2.d (((p ⁻¹ᵁ W').ι.appIso T).inv a) := by
  let := chartOver p hW'
  exact congrArg (fun d ↦ d.d a)
    ((p ⁻¹ᵁ W').toScheme.relativeDifferentialsHomEquiv_symm_fac Γ(W, W') (dInv p hW'))

private theorem homU_app_d (T : (p ⁻¹ᵁ W').toScheme.Opens) (a : Γ(V, (p ⁻¹ᵁ W').ι ''ᵁ T)) :
    letI := chartOver p hW'
    (homU p hW').app T ((schemeDifferentialPair p).2.d a) =
      ((p ⁻¹ᵁ W').toScheme.universalDerivation Γ(W, W')).d (((p ⁻¹ᵁ W').ι.appIso T).hom a) := by
  let := chartOver p hW'
  let f := (p ⁻¹ᵁ W').ι
  let X := (p ⁻¹ᵁ W').toScheme
  change (X.relativeDifferentials Γ(W, W')).presheaf.map
      (eqToHom (f.preimage_image_eq T).symm).op
        ((phiV p hW').val.app (op (f ''ᵁ T)) ((schemeDifferentialPair p).2.d a)) = _
  rw [phiV_d]
  exact ((X.universalDerivation Γ(W, W')).d_map
    (eqToHom (f.preimage_image_eq T).symm).op (f.app (f ''ᵁ T) a)).symm.trans
      (congrArg (X.universalDerivation Γ(W, W')).d
        (ConcreteCategory.congr_hom (f.appIso_hom T) a).symm)

private noncomputable def isoU :
    letI := chartOver p hW'
    (OmV p).restrict (p ⁻¹ᵁ W').ι ≅ (p ⁻¹ᵁ W').toScheme.relativeDifferentials Γ(W, W') :=
  letI := chartOver p hW'
  { hom := homU p hW'
    inv := invU p hW'
    hom_inv_id := by
      let f := (p ⁻¹ᵁ W').ι
      apply ((Scheme.Modules.restrictAdjunction f).homEquiv _ _).injective
      apply OmV_hom_ext p
      intro U a
      change (invU p hW').app (f ⁻¹ᵁ U.unop)
          ((homU p hW').app (f ⁻¹ᵁ U.unop)
            ((OmV p).val.map (homOfLE (f.image_preimage_le U.unop)).op
              ((schemeDifferentialPair p).2.d a))) =
        (OmV p).val.map (homOfLE (f.image_preimage_le U.unop)).op
          ((schemeDifferentialPair p).2.d a)
      have hd := (schemeDifferentialPair p).2.d_map (homOfLE (f.image_preimage_le U.unop)).op a
      refine (congrArg (fun z ↦ (invU p hW').app (f ⁻¹ᵁ U.unop)
        ((homU p hW').app (f ⁻¹ᵁ U.unop) z)) hd.symm).trans ?_
      refine Eq.trans ?_ hd
      rw [homU_app_d, invU_app_d, Iso.hom_inv_id_apply]
    inv_hom_id := by
      apply Scheme.relativeDifferentials_hom_ext Γ(W, W')
      intro U a
      change (homU p hW').app U.unop
          ((invU p hW').app U.unop
            (((p ⁻¹ᵁ W').toScheme.universalDerivation Γ(W, W')).d a)) =
        ((p ⁻¹ᵁ W').toScheme.universalDerivation Γ(W, W')).d a
      rw [invU_app_d, homU_app_d, Iso.inv_hom_id_apply] }

end SchemeQuasicoherentHelpers

/-- The ordinary differential sheaf of a scheme morphism is quasi-coherent. -/
@[blueprint "stack_relative_differential_scheme_quasicoherent"]
theorem schemeDifferentialPair_isQuasicoherent {V W : Scheme.{u}} (p : V ⟶ W) :
    (show V.Modules from (schemeDifferentialPair p).1).IsQuasicoherent := by
  rw [Scheme.Modules.isQuasicoherent_iff_of_iSup_eq_top _
    (fun W' : W.affineOpens => p ⁻¹ᵁ (W' : W.Opens))
    (by rw [← Scheme.Hom.preimage_iSup, iSup_affineOpens_eq_top, Scheme.Hom.preimage_top])]
  intro W'
  let := chartOver p W'.2
  exact (SheafOfModules.isQuasicoherent (p ⁻¹ᵁ (W' : W.Opens)).toScheme.ringCatSheaf).prop_of_iso
    (isoU p W'.2).symm inferInstance

end HodgeAtoms
