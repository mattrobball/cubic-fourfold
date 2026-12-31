module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.algebraic_stack
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_pseudofunctor_hom
public import HodgeAtoms.Nodes.«def».stack_layer.of_alg_space
public import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.pt
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.two_fibre_product_stack
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.def.stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.groupoid.AffineSchemeGroupoid
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo
public import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.«def».stack_layer.representation_projection.toBase_app
import HodgeAtoms.Nodes.«def».stack_layer.representation_source_projection.toSource_app
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_exists_glued_scheme_overlap_pair_open_projections_open
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_exists_glued_scheme_overlap_pair_open_saturated_image
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.glue_well_nigh_affine_coarse_spaces.relation_chart_coarse_exists_glued_scheme_overlap_pair_open_saturation
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.integral_coarse_moduli_space.coarse_moduli_space_separated.coarse_map_universally_closed.well_nigh_affine_coarse_geometric_injective
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.objOf
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.rep_points_public.pointOf_eq_iff
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.FieldTheory.AlgebraicClosure
import TauCeti.AlgebraicGeometry.Quotient.EquivalenceRelation

public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Helper for `second_immersion`: given a quotient map `q : P ⟶ V` factoring through an
open immersion `f : V ⟶ U` and a coarse invariant-ring map `qq : A ⟶ U` of an affine scheme
groupoid `G : AffineSchemeGroupoid A R`, every section on an open `W'` of a homeomorphic
scheme `V'` with a compatible map `q' : P ⟶ V'` pulls back to the image of `q.app` on the
corresponding open of `V`. -/
private theorem subPullbackAux
    {P V V' A U R : Scheme.{u}}
    (hA : IsAffine A) (hR : IsAffine R)
    (G : AffineSchemeGroupoid A R)
    (qq : A ⟶ U)
    (d : U ≅ Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom)))
    (hqq_d : qq ≫ d.hom =
      A.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
        (Subring.subtype (G.source.appTop.hom.eqLocus G.target.appTop.hom))))
    (hsq : G.source ≫ qq = G.target ≫ qq)
    (π : P ⟶ A) [IsOpenImmersion π]
    (f : V ⟶ U) [IsOpenImmersion f]
    (q : P ⟶ V) (hqsurj : Surjective q)
    (q' : P ⟶ V')
    (hfac : q ≫ f = π ≫ qq)
    (htop : V.carrier ≃ₜ V'.carrier)
    (hsat : ∀ x y : A.carrier, qq.base y = qq.base x →
      (y ∈ Set.range π.base ↔ x ∈ Set.range π.base))
    (hrel : ∀ (T : Scheme.{u}) (r : T ⟶ R) (r₁ r₂ : T ⟶ P),
      r₁ ≫ π = r ≫ G.source → r₂ ≫ π = r ≫ G.target → r₁ ≫ q' = r₂ ≫ q')
    (hqapp_inj : ∀ W : V.Opens, Function.Injective (q.app W))
    (hpre_eq : ∀ W' : V'.Opens,
      q' ⁻¹ᵁ W' = q ⁻¹ᵁ ((TopologicalSpace.Opens.map (TopCat.ofHom htop.toContinuousMap)).obj W'))
    (W' : V'.Opens) (s : Γ(V', W')) :
    ∃ t : Γ(V, (TopologicalSpace.Opens.map (TopCat.ofHom htop.toContinuousMap)).obj W'),
      q.app ((TopologicalSpace.Opens.map (TopCat.ofHom htop.toContinuousMap)).obj W') t =
        P.presheaf.map (eqToHom (hpre_eq W').symm).op (q'.app W' s) := by
  -- Exactness of localization for `eqLocus`.
  have hloc_eq : ∀ {A₀ R₀ Ab Rb : Type u} [CommRing A₀] [CommRing R₀]
      [CommRing Ab] [CommRing Rb] (s₀ t₀ : A₀ →+* R₀)
      (b : s₀.eqLocus t₀)
      [Algebra A₀ Ab] [IsLocalization.Away b.val Ab]
      [Algebra R₀ Rb] [IsLocalization.Away (s₀ b.val) Rb]
      (sb tb : Ab →+* Rb)
      (hsb : ∀ a : A₀, sb (algebraMap A₀ Ab a) = algebraMap R₀ Rb (s₀ a))
      (htb : ∀ a : A₀, tb (algebraMap A₀ Ab a) = algebraMap R₀ Rb (t₀ a))
      (σ : Ab), sb σ = tb σ →
      ∃ (c : s₀.eqLocus t₀) (k : ℕ),
        algebraMap A₀ Ab c.val = algebraMap A₀ Ab (b.val ^ k) * σ := by
    intro A₀ R₀ Ab Rb _ _ _ _ s₀ t₀ b _ _ _ _ sb tb hsb htb σ hσ
    obtain ⟨⟨a, d⟩, had⟩ := IsLocalization.surj (Submonoid.powers b.val) σ
    obtain ⟨n, hn⟩ := d.property
    have had' : σ * algebraMap A₀ Ab (b.val ^ n) = algebraMap A₀ Ab a := by
      have : (d : A₀) = b.val ^ n := hn.symm
      rw [← this]; exact had
    have hst_eq : algebraMap R₀ Rb (s₀ a) = algebraMap R₀ Rb (t₀ a) := by
      have h1 := congrArg sb had'
      have h2 := congrArg tb had'
      rw [map_mul, hsb, hsb] at h1
      rw [map_mul, htb, htb] at h2
      have hpow : s₀ (b.val ^ n) = t₀ (b.val ^ n) := by
        rw [map_pow, map_pow, b.property]
      rw [← hσ, ← hpow] at h2
      exact h1.symm.trans h2
    obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
      (IsLocalization.eq_iff_exists (Submonoid.powers (s₀ b.val)) Rb).mp hst_eq
    have hc : s₀ (b.val ^ m * a) = t₀ (b.val ^ m * a) := by
      rw [map_mul, map_mul, map_pow, map_pow, ← b.property]
      simpa only [map_pow] using hm
    refine ⟨⟨b.val ^ m * a, hc⟩, m + n, ?_⟩
    rw [map_mul, pow_add, map_mul, mul_assoc, mul_comm (algebraMap A₀ Ab (b.val ^ n)) σ, had']
  let W : V.Opens := (TopologicalSpace.Opens.map (TopCat.ofHom htop.toContinuousMap)).obj W'
  let B := G.source.appTop.hom.eqLocus G.target.appTop.hom
  let s₀ : Γ(A, ⊤) →+* Γ(R, ⊤) := G.source.appTop.hom
  let t₀ : Γ(A, ⊤) →+* Γ(R, ⊤) := G.target.appTop.hom
  let q0 : A ⟶ Spec (.of ↥B) := (A).isoSpec.hom ≫ Spec.map (CommRingCat.ofHom B.subtype)
  have hq0_eq : q0 = qq ≫ d.hom := hqq_d.symm
  let σ₀ : Γ(P, q ⁻¹ᵁ W) :=
    (P).presheaf.map (eqToHom (hpre_eq W').symm).op (q'.app W' s)
  -- Every point `v ∈ W` has a basic affine open `D_b ⊆ W` from `Spec B_i` on which `σ₀` descends.
  let UW : (U).Opens := ⟨f.base '' W, f.isOpenEmbedding.isOpenMap _ W.isOpen⟩
  have hloc_open : ∀ v ∈ W, ∃ (b : B),
      d.hom.base (f.base v) ∈ PrimeSpectrum.basicOpen b ∧
      d.hom ⁻¹ᵁ (PrimeSpectrum.basicOpen b : (Spec (.of ↥B)).Opens) ≤ UW := by
    intro v hv
    let Sopen : Set (Spec (.of ↥B)) := d.inv.base ⁻¹' (UW : Set (U))
    have hSopen : IsOpen Sopen := UW.isOpen.preimage d.inv.continuous
    have hxS : d.hom.base (f.base v) ∈ Sopen := by
      change d.inv.base (d.hom.base (f.base v)) ∈ UW
      have hid : d.inv.base (d.hom.base (f.base v)) = f.base v :=
        congrArg (fun m : U ⟶ U => m.base (f.base v)) d.hom_inv_id
      rw [hid]; exact ⟨v, hv, rfl⟩
    obtain ⟨U₀, hU₀mem, hxb, hbsub⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hxS hSopen
    obtain ⟨b, hbU₀⟩ := hU₀mem
    refine ⟨b, show d.hom.base (f.base v) ∈ (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum ↥B)) from
        by rw [show ((PrimeSpectrum.basicOpen b : Set (PrimeSpectrum ↥B))) = U₀ from hbU₀]; exact hxb,
      fun u hu => ?_⟩
    have hu' : d.hom.base u ∈ (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum ↥B)) := hu
    have huS : d.hom.base u ∈ Sopen := hbsub (by
      rw [← show ((PrimeSpectrum.basicOpen b : Set (PrimeSpectrum ↥B))) = U₀ from hbU₀]
      exact hu')
    change d.inv.base (d.hom.base u) ∈ UW at huS
    have hid : d.inv.base (d.hom.base u) = u :=
      congrArg (fun m : U ⟶ U => m.base u) d.hom_inv_id
    rwa [hid] at huS
  have hDb_le_W : ∀ (b : B),
      d.hom ⁻¹ᵁ (PrimeSpectrum.basicOpen b : (Spec (.of ↥B)).Opens) ≤ UW →
      f ⁻¹ᵁ (d.hom ⁻¹ᵁ (PrimeSpectrum.basicOpen b : (Spec (.of ↥B)).Opens)) ≤ W := by
    intro b hbUW u hu
    have hmem : f.base u ∈ UW := hbUW hu
    obtain ⟨u', hu'W, hu'eq⟩ := hmem
    have := f.isOpenEmbedding.injective hu'eq
    rwa [← this]
  -- On each such basic open `b`, build the descended section `t_b ∈ Γ(V, D_b)`.
  have hlocal_sec : ∀ (b : B)
      (hbUW : d.hom ⁻¹ᵁ (PrimeSpectrum.basicOpen b : (Spec (.of ↥B)).Opens) ≤ UW),
      ∃ tb : Γ(V, f ⁻¹ᵁ (d.hom ⁻¹ᵁ (PrimeSpectrum.basicOpen b : (Spec (.of ↥B)).Opens))),
        q.app _ tb = (P).presheaf.map (homOfLE (show
          q ⁻¹ᵁ (f ⁻¹ᵁ (d.hom ⁻¹ᵁ (PrimeSpectrum.basicOpen b : (Spec (.of ↥B)).Opens))) ≤
            q ⁻¹ᵁ W from fun p hp => hDb_le_W b hbUW hp)).op σ₀ := by
    intro b hbUW
    have hbW : f ⁻¹ᵁ (d.hom ⁻¹ᵁ (PrimeSpectrum.basicOpen b : (Spec (.of ↥B)).Opens)) ≤ W :=
      hDb_le_W b hbUW
    let Ub : (U).Opens := d.hom ⁻¹ᵁ (PrimeSpectrum.basicOpen b : (Spec (.of ↥B)).Opens)
    let Db : V.Opens := f ⁻¹ᵁ Ub
    let Ab : (A).Opens := (qq) ⁻¹ᵁ Ub
    let Rb : R.Opens := G.source ⁻¹ᵁ Ab
    have hAb_eq : Ab = (A).basicOpen b.val := by
      have h1 : Ab = q0 ⁻¹ᵁ (PrimeSpectrum.basicOpen b : (Spec (.of ↥B)).Opens) := by
        ext a
        have heq : (qq ≫ d.hom).base a = q0.base a :=
          congrArg (fun m : A ⟶ Spec (.of ↥B) => m.base a) hq0_eq.symm
        exact Iff.of_eq (congrArg (· ∈ (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum ↥B))) heq)
      rw [h1]
      have h2 : (PrimeSpectrum.basicOpen b : (Spec (.of ↥B)).Opens) =
          (Spec (.of ↥B)).basicOpen ((Scheme.ΓSpecIso (.of ↥B)).inv b) :=
        (basicOpen_eq_of_affine (R := .of ↥B) b).symm
      rw [h2]
      have hpre1 : q0 ⁻¹ᵁ (Spec (.of ↥B)).basicOpen ((Scheme.ΓSpecIso (.of ↥B)).inv b) =
          (A).isoSpec.hom ⁻¹ᵁ (Spec.map (CommRingCat.ofHom B.subtype) ⁻¹ᵁ
            (Spec (.of ↥B)).basicOpen ((Scheme.ΓSpecIso (.of ↥B)).inv b)) := rfl
      rw [hpre1]
      have htop_i : (A).isoSpec.hom ⁻¹ᵁ
          ((Spec.map (CommRingCat.ofHom B.subtype)) ⁻¹ᵁ
            (Spec (.of ↥B)).basicOpen ((Scheme.ΓSpecIso (.of ↥B)).inv b)) =
          (A).basicOpen b.val := by
        rw [Scheme.preimage_basicOpen (f := Spec.map (CommRingCat.ofHom B.subtype))]
        have h1 : (Spec.map (CommRingCat.ofHom B.subtype)).app ⊤ ((Scheme.ΓSpecIso (.of ↥B)).inv b) =
            (Scheme.ΓSpecIso Γ(A, ⊤)).inv b.val := by
          have hn' : (Scheme.ΓSpecIso (.of ↥B)).inv ≫ (Spec.map (CommRingCat.ofHom B.subtype)).appTop =
              CommRingCat.ofHom B.subtype ≫ (Scheme.ΓSpecIso (.of Γ(A, ⊤))).inv :=
            (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom B.subtype)).symm
          exact congrArg (fun m => m b) hn'
        rw [h1]
        erw [Scheme.preimage_basicOpen (f := (A).isoSpec.hom)]
        have h2 : (A).isoSpec.hom.appTop ((Scheme.ΓSpecIso (.of Γ(A, ⊤))).inv b.val) = b.val := by
          have h := Scheme.toSpecΓ_appTop (A)
          rw [show (A).isoSpec.hom = (A).toSpecΓ from rfl, h]
          exact Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of Γ(A, ⊤))) b.val
        exact congrArg (A).basicOpen h2
      exact htop_i
    have hRb_eq : Rb = R.basicOpen (s₀ b.val) := by
      change G.source ⁻¹ᵁ Ab = _
      rw [hAb_eq, Scheme.preimage_basicOpen]
      rfl
    have hRb_eq_t : G.target ⁻¹ᵁ Ab = Rb := by
      ext r
      change (G.target ≫ qq).base r ∈ Ub ↔ (G.source ≫ qq).base r ∈ Ub
      rw [hsq]
    have hAb_sub : (Ab : Set (A).carrier) ⊆ Set.range (π).base := by
      intro a ha
      have hfa : (qq).base a ∈ Set.range f.base := by
        obtain ⟨v, -, hv⟩ := hbUW ha
        exact ⟨v, hv⟩
      obtain ⟨v, hv⟩ := hfa
      obtain ⟨p, hpv⟩ := hqsurj.surj v
      have haq : (qq).base a = (qq).base ((π).base p) := by
        rw [← hv, ← hpv]
        exact congrArg (fun m : P ⟶ U => m.base p) hfac
      exact (hsat ((π).base p) a haq).mpr ⟨p, rfl⟩
    let uAb : Ab.toScheme ⟶ P :=
      IsOpenImmersion.lift (π) Ab.ι (by rintro _ ⟨a, rfl⟩; exact hAb_sub a.property)
    have huAb : uAb ≫ π = Ab.ι := IsOpenImmersion.lift_fac ..
    have huAb_mem : ∀ a : Ab.toScheme, uAb.base a ∈ q ⁻¹ᵁ W := by
      intro a
      have h1 : f.base (q.base (uAb.base a)) = (qq).base a.val := by
        have h2 := congrArg (fun m : Ab.toScheme ⟶ U => m.base a)
          (show uAb ≫ q ≫ f = Ab.ι ≫ qq by
            rw [hfac, ← Category.assoc, huAb])
        exact h2
      have h3 : (qq).base a.val ∈ Ub := a.property
      have h4 : f.base (q.base (uAb.base a)) ∈ Ub := by rwa [h1]
      exact hbW h4
    have hπi_pre : π ⁻¹ᵁ Ab = q ⁻¹ᵁ Db := by
      ext p
      have h1 : f.base (q.base p) = (qq).base ((π).base p) :=
        congrArg (fun m : P ⟶ U => m.base p) hfac
      change (qq).base ((π).base p) ∈ Ub ↔ f.base (q.base p) ∈ Ub
      rw [h1]
    have hσb_exists : ∃ σb : Γ(A, Ab),
        (π).app Ab σb =
          (P).presheaf.map (homOfLE (show π ⁻¹ᵁ Ab ≤ q ⁻¹ᵁ W from by
            rw [hπi_pre]; intro p hp; exact hbW hp)).op σ₀ := by
      let σ_res : Γ(P, π ⁻¹ᵁ Ab) :=
        (P).presheaf.map (homOfLE (show π ⁻¹ᵁ Ab ≤ q ⁻¹ᵁ W from by
          rw [hπi_pre]; intro p hp; exact hbW hp)).op σ₀
      let e_inv : (π ⁻¹ᵁ Ab).toScheme ⟶ Ab.toScheme :=
        IsOpenImmersion.lift Ab.ι ((π ⁻¹ᵁ Ab).ι ≫ π) (by
          rintro _ ⟨p, rfl⟩
          exact ⟨⟨(π).base p.val, p.property⟩, rfl⟩)
      have he_inv_fac : e_inv ≫ Ab.ι = (π ⁻¹ᵁ Ab).ι ≫ π :=
        IsOpenImmersion.lift_fac ..
      let e : Ab.toScheme ⟶ (π ⁻¹ᵁ Ab).toScheme :=
        IsOpenImmersion.lift (π ⁻¹ᵁ Ab).ι uAb (by
          rintro _ ⟨a, rfl⟩
          have h1 : (π).base (uAb.base a) = a.val :=
            congrArg (fun m : Ab.toScheme ⟶ A => m.base a) huAb
          refine ⟨⟨uAb.base a, ?_⟩, rfl⟩
          change (π).base (uAb.base a) ∈ Ab
          rw [h1]; exact a.property)
      have he_fac : e ≫ (π ⁻¹ᵁ Ab).ι = uAb := IsOpenImmersion.lift_fac ..
      have : Mono Ab.ι := IsOpenImmersion.le_monomorphisms Ab.ι inferInstance
      have : Mono (π ⁻¹ᵁ Ab).ι := IsOpenImmersion.le_monomorphisms _ inferInstance
      have : Mono (π) := IsOpenImmersion.le_monomorphisms (π) inferInstance
      have he_inv_e : e_inv ≫ e = 𝟙 _ := by
        rw [← cancel_mono (π ⁻¹ᵁ Ab).ι, ← cancel_mono (π), Category.id_comp]
        calc ((e_inv ≫ e) ≫ (π ⁻¹ᵁ Ab).ι) ≫ π
            = e_inv ≫ (e ≫ (π ⁻¹ᵁ Ab).ι) ≫ π := by simp only [Category.assoc]
          _ = e_inv ≫ uAb ≫ π := by rw [he_fac]
          _ = e_inv ≫ Ab.ι := by rw [huAb]
          _ = (π ⁻¹ᵁ Ab).ι ≫ π := he_inv_fac
      have he_e_inv : e ≫ e_inv = 𝟙 _ := by
        rw [← cancel_mono Ab.ι, Category.assoc, he_inv_fac, ← Category.assoc,
          he_fac, huAb, Category.id_comp]
      have hcomp_appTop : e.appTop ≫ e_inv.appTop = 𝟙 _ := by
        rw [← Scheme.Hom.comp_appTop, he_inv_e, Scheme.Hom.id_appTop]
      have hcongr_appLE : ∀ {X Y : Scheme.{u}} {f g : X ⟶ Y} (_h : f = g)
          {U : Y.Opens} {V : X.Opens} (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U),
          f.appLE U V hf = g.appLE U V hg := by
        rintro X Y f _ rfl U V _ _; rfl
      have hπi_app_eq : Ab.topIso.inv ≫ e_inv.appTop =
          (π).app Ab ≫ (π ⁻¹ᵁ Ab).topIso.inv := by
        have h_le1 : ⊤ ≤ (e_inv ≫ Ab.ι) ⁻¹ᵁ Ab := by
          intro p _
          change (e_inv ≫ Ab.ι).base p ∈ Ab
          have hp := congrArg (fun m : (π ⁻¹ᵁ Ab).toScheme ⟶ A => m.base p) he_inv_fac
          rw [hp]; exact p.property
        have h_le2 : ⊤ ≤ ((π ⁻¹ᵁ Ab).ι ≫ π) ⁻¹ᵁ Ab := by
          intro p _; exact p.property
        have h := hcongr_appLE he_inv_fac h_le1 h_le2
        have hl : (e_inv ≫ Ab.ι).appLE Ab ⊤ h_le1 = Ab.topIso.inv ≫ e_inv.appTop := by
          rw [← Scheme.Hom.appLE_comp_appLE e_inv Ab.ι Ab ⊤ ⊤ (by intro a _; exact a.property) le_rfl]
          simp only [Scheme.Opens.topIso_inv, Scheme.Hom.appLE, Scheme.Opens.ι_app,
            Scheme.Hom.appTop]
          congr 1
          · erw [← (A).presheaf.map_comp]
            exact congrArg (A).presheaf.map (Subsingleton.elim _ _)
          · erw [show (homOfLE (show ⊤ ≤ e_inv ⁻¹ᵁ ⊤ from le_rfl)).op =
                𝟙 (op (⊤ : (π ⁻¹ᵁ Ab).toScheme.Opens)) from Subsingleton.elim _ _,
              (π ⁻¹ᵁ Ab).toScheme.presheaf.map_id, Category.comp_id]
        have hr : ((π ⁻¹ᵁ Ab).ι ≫ π).appLE Ab ⊤ h_le2 =
            (π).app Ab ≫ (π ⁻¹ᵁ Ab).topIso.inv := by
          rw [Scheme.Hom.comp_appLE]
          congr 1
          simp only [Scheme.Opens.topIso_inv, Scheme.Hom.appLE, Scheme.Opens.ι_app]
          erw [← (P).presheaf.map_comp]
          exact congrArg (P).presheaf.map (Subsingleton.elim _ _)
        rwa [hl, hr] at h
      let σb : Γ(A, Ab) := Ab.topIso.hom (e.appTop ((π ⁻¹ᵁ Ab).topIso.inv σ_res))
      refine ⟨σb, ?_⟩
      have heq : (π ⁻¹ᵁ Ab).topIso.inv ((π).app Ab σb) =
          (π ⁻¹ᵁ Ab).topIso.inv σ_res := by
        have h1 := ConcreteCategory.congr_hom hπi_app_eq.symm σb
        have h1' : (π ⁻¹ᵁ Ab).topIso.inv ((π).app Ab σb) =
            e_inv.appTop (Ab.topIso.inv σb) := h1
        rw [h1']
        dsimp only [σb]
        rw [Iso.hom_inv_id_apply Ab.topIso]
        exact ConcreteCategory.congr_hom hcomp_appTop _
      have hhom := congrArg (π ⁻¹ᵁ Ab).topIso.hom heq
      simpa only [← CommRingCat.comp_apply, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, CommRingCat.id_apply] using hhom
    obtain ⟨σb, hσb⟩ := hσb_exists
    have hσb_inv : (G.source.app Ab) σb =
        (R.presheaf.map (eqToHom hRb_eq_t.symm).op) ((G.target.app Ab) σb) := by
      have hcongr_appLE : ∀ {X Y : Scheme.{u}} {f g : X ⟶ Y} (_h : f = g)
          {U : Y.Opens} {V : X.Opens} (hf : V ≤ f ⁻¹ᵁ U) (hg : V ≤ g ⁻¹ᵁ U) (x : Γ(Y, U)),
          f.appLE U V hf x = g.appLE U V hg x := by
        rintro X Y f _ rfl U V _ _ _; rfl
      let uAb_s : Rb.toScheme ⟶ Ab.toScheme :=
        IsOpenImmersion.lift Ab.ι (Rb.ι ≫ G.source) (by
          rintro _ ⟨r, rfl⟩
          exact ⟨⟨G.source.base r.val, r.property⟩, rfl⟩)
      let uAb_t : Rb.toScheme ⟶ Ab.toScheme :=
        IsOpenImmersion.lift Ab.ι (Rb.ι ≫ G.target) (by
          rintro _ ⟨r, rfl⟩
          exact ⟨⟨G.target.base r.val, hRb_eq_t.symm.le r.property⟩, rfl⟩)
      have huAb_s : uAb_s ≫ Ab.ι = Rb.ι ≫ G.source := IsOpenImmersion.lift_fac ..
      have huAb_t : uAb_t ≫ Ab.ι = Rb.ι ≫ G.target := IsOpenImmersion.lift_fac ..
      let r₁ : Rb.toScheme ⟶ P := uAb_s ≫ uAb
      let r₂ : Rb.toScheme ⟶ P := uAb_t ≫ uAb
      have hr₁ : r₁ ≫ π = Rb.ι ≫ G.source := by
        dsimp only [r₁]; rw [Category.assoc, huAb, huAb_s]
      have hr₂ : r₂ ≫ π = Rb.ι ≫ G.target := by
        dsimp only [r₂]; rw [Category.assoc, huAb, huAb_t]
      have hreq : r₁ ≫ q' = r₂ ≫ q' := hrel Rb.toScheme Rb.ι r₁ r₂ hr₁ hr₂
      have h1_le : ⊤ ≤ (r₁ ≫ q') ⁻¹ᵁ W' := by
        intro r _
        have : r₁.base r ∈ q ⁻¹ᵁ W := huAb_mem (uAb_s.base r)
        change r₁.base r ∈ q' ⁻¹ᵁ W'
        rwa [hpre_eq W']
      have h2_le : ⊤ ≤ (r₂ ≫ q') ⁻¹ᵁ W' := by
        intro r _
        have : r₂.base r ∈ q ⁻¹ᵁ W := huAb_mem (uAb_t.base r)
        change r₂.base r ∈ q' ⁻¹ᵁ W'
        rwa [hpre_eq W']
      have h1_Ab : ⊤ ≤ (r₁ ≫ π) ⁻¹ᵁ Ab := by
        intro r _
        have := congrArg (fun m : Rb.toScheme ⟶ A => m.base r) hr₁
        change (r₁ ≫ π).base r ∈ Ab
        rw [this]; exact r.property
      have h2_Ab : ⊤ ≤ (r₂ ≫ π) ⁻¹ᵁ Ab := by
        intro r _
        have := congrArg (fun m : Rb.toScheme ⟶ A => m.base r) hr₂
        change (r₂ ≫ π).base r ∈ Ab
        rw [this]; exact hRb_eq_t.symm.le r.property
      have hLHS : (r₁ ≫ q').appLE W' ⊤ h1_le s =
          (Rb.ι ≫ G.source).appLE Ab ⊤ (by intro r _; exact r.property) σb := by
        have hstep1 : (r₁ ≫ q').appLE W' ⊤ h1_le s =
            r₁.appLE (π ⁻¹ᵁ Ab) ⊤ h1_Ab
              ((P).presheaf.map (homOfLE (show π ⁻¹ᵁ Ab ≤ q ⁻¹ᵁ W from by
                rw [hπi_pre]; intro p hp; exact hbW hp)).op σ₀) := by
          rw [Scheme.Hom.comp_appLE]
          dsimp only [σ₀]
          simp only [Scheme.Hom.appLE, CommRingCat.comp_apply]
          have hnat := NatTrans.naturality_apply r₁.c
            (homOfLE (show π ⁻¹ᵁ Ab ≤ q' ⁻¹ᵁ W' from by
              rw [hpre_eq W', hπi_pre]; intro p hp; exact hbW hp)).op (q'.app W' s)
          change Rb.toScheme.presheaf.map _ (r₁.app (q' ⁻¹ᵁ W') (q'.app W' s)) =
            Rb.toScheme.presheaf.map _ (r₁.app (π ⁻¹ᵁ Ab)
              ((P).presheaf.map _ ((P).presheaf.map _ (q'.app W' s))))
          have hcollapse : (P).presheaf.map (homOfLE (show π ⁻¹ᵁ Ab ≤ q ⁻¹ᵁ W from by
                rw [hπi_pre]; intro p hp; exact hbW hp)).op
              ((P).presheaf.map (eqToHom (hpre_eq W').symm).op (q'.app W' s)) =
            (P).presheaf.map (homOfLE (show π ⁻¹ᵁ Ab ≤ q' ⁻¹ᵁ W' from by
              rw [hpre_eq W', hπi_pre]; intro p hp; exact hbW hp)).op (q'.app W' s) := by
            rw [← CommRingCat.comp_apply, ← (P).presheaf.map_comp]
            exact ConcreteCategory.congr_hom
              (congrArg (P).presheaf.map (Subsingleton.elim _ _)) _
          rw [hcollapse, hnat]
          symm
          rw [← CommRingCat.comp_apply]
          erw [← Rb.toScheme.presheaf.map_comp]
          exact ConcreteCategory.congr_hom
            (congrArg Rb.toScheme.presheaf.map (Subsingleton.elim _ _)) _
        rw [hstep1, ← hσb]
        have hcomp : r₁.appLE (π ⁻¹ᵁ Ab) ⊤ h1_Ab ((π).app Ab σb) =
            (r₁ ≫ π).appLE Ab ⊤ h1_Ab σb := by
          rw [Scheme.Hom.comp_appLE]; rfl
        rw [hcomp]
        exact hcongr_appLE hr₁ h1_Ab (by intro r _; exact r.property) σb
      have hRHS : (r₂ ≫ q').appLE W' ⊤ h2_le s =
          (Rb.ι ≫ G.target).appLE Ab ⊤ (by intro r _; exact hRb_eq_t.symm.le r.property) σb := by
        have hstep1 : (r₂ ≫ q').appLE W' ⊤ h2_le s =
            r₂.appLE (π ⁻¹ᵁ Ab) ⊤ h2_Ab
              ((P).presheaf.map (homOfLE (show π ⁻¹ᵁ Ab ≤ q ⁻¹ᵁ W from by
                rw [hπi_pre]; intro p hp; exact hbW hp)).op σ₀) := by
          rw [Scheme.Hom.comp_appLE]
          dsimp only [σ₀]
          simp only [Scheme.Hom.appLE, CommRingCat.comp_apply]
          have hnat := NatTrans.naturality_apply r₂.c
            (homOfLE (show π ⁻¹ᵁ Ab ≤ q' ⁻¹ᵁ W' from by
              rw [hpre_eq W', hπi_pre]; intro p hp; exact hbW hp)).op (q'.app W' s)
          change Rb.toScheme.presheaf.map _ (r₂.app (q' ⁻¹ᵁ W') (q'.app W' s)) =
            Rb.toScheme.presheaf.map _ (r₂.app (π ⁻¹ᵁ Ab)
              ((P).presheaf.map _ ((P).presheaf.map _ (q'.app W' s))))
          have hcollapse : (P).presheaf.map (homOfLE (show π ⁻¹ᵁ Ab ≤ q ⁻¹ᵁ W from by
                rw [hπi_pre]; intro p hp; exact hbW hp)).op
              ((P).presheaf.map (eqToHom (hpre_eq W').symm).op (q'.app W' s)) =
            (P).presheaf.map (homOfLE (show π ⁻¹ᵁ Ab ≤ q' ⁻¹ᵁ W' from by
              rw [hpre_eq W', hπi_pre]; intro p hp; exact hbW hp)).op (q'.app W' s) := by
            rw [← CommRingCat.comp_apply, ← (P).presheaf.map_comp]
            exact ConcreteCategory.congr_hom
              (congrArg (P).presheaf.map (Subsingleton.elim _ _)) _
          rw [hcollapse, hnat]
          symm
          rw [← CommRingCat.comp_apply]
          erw [← Rb.toScheme.presheaf.map_comp]
          exact ConcreteCategory.congr_hom
            (congrArg Rb.toScheme.presheaf.map (Subsingleton.elim _ _)) _
        rw [hstep1, ← hσb]
        have hcomp : r₂.appLE (π ⁻¹ᵁ Ab) ⊤ h2_Ab ((π).app Ab σb) =
            (r₂ ≫ π).appLE Ab ⊤ h2_Ab σb := by
          rw [Scheme.Hom.comp_appLE]; rfl
        rw [hcomp]
        exact hcongr_appLE hr₂ h2_Ab (by intro r _; exact hRb_eq_t.symm.le r.property) σb
      have hmid : (Rb.ι ≫ G.source).appLE Ab ⊤ (by intro r _; exact r.property) σb =
          (Rb.ι ≫ G.target).appLE Ab ⊤ (by intro r _; exact hRb_eq_t.symm.le r.property) σb := by
        rw [← hLHS, ← hRHS]
        exact hcongr_appLE hreq h1_le h2_le s
      have hL : (Rb.ι ≫ G.source).appLE Ab ⊤ (by intro r _; exact r.property) σb =
          Rb.topIso.inv ((G.source.app Ab) σb) := by
        simp only [Scheme.Hom.appLE, Scheme.Hom.comp_app,
          Scheme.Opens.topIso_inv, Scheme.Opens.ι_app]
        have hι_top : Rb.ι ''ᵁ (⊤ : Rb.toScheme.Opens) ≤ Rb.ι ''ᵁ (Rb.ι ⁻¹ᵁ (G.source ⁻¹ᵁ Ab)) := by
          intro x hx; obtain ⟨r, -, rfl⟩ := hx; exact ⟨r, r.property, rfl⟩
        have : (G.source.app Ab ≫ R.presheaf.map (homOfLE (by
              intro x hx; obtain ⟨r, hr, rfl⟩ := hx; exact hr)).op) ≫
            R.presheaf.map (homOfLE hι_top).op =
          G.source.app Ab ≫ R.presheaf.map (eqToHom Rb.ι_image_top).op := by
          rw [Category.assoc, ← R.presheaf.map_comp]
          exact congrArg (G.source.app Ab ≫ ·)
            (congrArg R.presheaf.map (Subsingleton.elim _ _))
        exact ConcreteCategory.congr_hom this σb
      have hR : (Rb.ι ≫ G.target).appLE Ab ⊤ (by intro r _; exact hRb_eq_t.symm.le r.property) σb =
          Rb.topIso.inv ((R.presheaf.map (eqToHom hRb_eq_t.symm).op) ((G.target.app Ab) σb)) := by
        simp only [Scheme.Hom.appLE, Scheme.Hom.comp_app,
          Scheme.Opens.topIso_inv, Scheme.Opens.ι_app]
        have hι_top : Rb.ι ''ᵁ (⊤ : Rb.toScheme.Opens) ≤ Rb.ι ''ᵁ (Rb.ι ⁻¹ᵁ (G.target ⁻¹ᵁ Ab)) := by
          intro x hx; obtain ⟨r, -, rfl⟩ := hx; exact ⟨r, hRb_eq_t.symm.le r.property, rfl⟩
        have : (G.target.app Ab ≫ R.presheaf.map (homOfLE (by
              intro x hx; obtain ⟨r, hr, rfl⟩ := hx; exact hr)).op) ≫
            R.presheaf.map (homOfLE hι_top).op =
          G.target.app Ab ≫ R.presheaf.map (eqToHom hRb_eq_t.symm).op ≫
            R.presheaf.map (eqToHom Rb.ι_image_top).op := by
          rw [Category.assoc, ← R.presheaf.map_comp, ← R.presheaf.map_comp]
          exact congrArg (G.target.app Ab ≫ ·)
            (congrArg R.presheaf.map (Subsingleton.elim _ _))
        exact ConcreteCategory.congr_hom this σb
      rw [hL, hR] at hmid
      have hhom := congrArg Rb.topIso.hom hmid
      simpa only [← CommRingCat.comp_apply, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, CommRingCat.id_apply] using hhom
    -- Apply `hloc_eq` to descend `σb` to `c / b^k`!
    haveI := hA
    haveI := hR
    haveI : IsLocalization.Away b.val Γ(A, (A).basicOpen b.val) :=
      (isAffineOpen_top (A)).isLocalization_basicOpen b.val
    haveI : IsLocalization.Away (s₀ b.val) Γ(R, R.basicOpen (s₀ b.val)) :=
      (isAffineOpen_top R).isLocalization_basicOpen (s₀ b.val)
    let σb' : Γ(A, (A).basicOpen b.val) :=
      (A).presheaf.map (eqToHom hAb_eq.symm).op σb
    let sb : Γ(A, (A).basicOpen b.val) →+* Γ(R, R.basicOpen (s₀ b.val)) :=
      ((R.presheaf.map (eqToHom hRb_eq.symm).op).hom.comp
        ((G.source.app Ab).hom.comp ((A).presheaf.map (eqToHom hAb_eq).op).hom))
    let tb : Γ(A, (A).basicOpen b.val) →+* Γ(R, R.basicOpen (s₀ b.val)) :=
      ((R.presheaf.map (eqToHom (hRb_eq_t.trans hRb_eq).symm).op).hom.comp
        ((G.target.app Ab).hom.comp ((A).presheaf.map (eqToHom hAb_eq).op).hom))
    have hsb_tb : sb σb' = tb σb' := by
      change (R.presheaf.map (eqToHom hRb_eq.symm).op)
          ((G.source.app Ab) ((A).presheaf.map (eqToHom hAb_eq).op
            ((A).presheaf.map (eqToHom hAb_eq.symm).op σb))) =
        (R.presheaf.map (eqToHom (hRb_eq_t.trans hRb_eq).symm).op)
          ((G.target.app Ab) ((A).presheaf.map (eqToHom hAb_eq).op
            ((A).presheaf.map (eqToHom hAb_eq.symm).op σb)))
      have hcancel : (A).presheaf.map (eqToHom hAb_eq).op
          ((A).presheaf.map (eqToHom hAb_eq.symm).op σb) = σb := by
        rw [← CommRingCat.comp_apply, ← (A).presheaf.map_comp,
          show (eqToHom hAb_eq.symm).op ≫ (eqToHom hAb_eq).op = 𝟙 _ from Subsingleton.elim _ _,
          (A).presheaf.map_id, CommRingCat.id_apply]
      rw [hcancel, hσb_inv, ← CommRingCat.comp_apply, ← R.presheaf.map_comp,
        show (eqToHom hRb_eq_t.symm).op ≫ (eqToHom hRb_eq.symm).op =
          (eqToHom (hRb_eq_t.trans hRb_eq).symm).op from Subsingleton.elim _ _]
    have hsb_alg : ∀ a : Γ(A, ⊤), sb (algebraMap _ _ a) = algebraMap _ _ (s₀ a) := by
      intro a
      change (R.presheaf.map (eqToHom hRb_eq.symm).op)
          ((G.source.app Ab) ((A).presheaf.map (eqToHom hAb_eq).op
            ((A).presheaf.map (homOfLE le_top).op a))) =
        R.presheaf.map (homOfLE le_top).op (G.source.app ⊤ a)
      have h1 : (A).presheaf.map (eqToHom hAb_eq).op
          ((A).presheaf.map (homOfLE (le_top : (A).basicOpen b.val ≤ ⊤)).op a) =
          (A).presheaf.map (homOfLE (le_top : Ab ≤ ⊤)).op a := by
        rw [← CommRingCat.comp_apply, ← (A).presheaf.map_comp,
          show (homOfLE (le_top : (A).basicOpen b.val ≤ ⊤)).op ≫ (eqToHom hAb_eq).op =
            (homOfLE (le_top : Ab ≤ ⊤)).op from Subsingleton.elim _ _]
      have h2 : (G.source.app Ab) ((A).presheaf.map (homOfLE (le_top : Ab ≤ ⊤)).op a) =
          R.presheaf.map (homOfLE (le_top : G.source ⁻¹ᵁ Ab ≤ ⊤)).op (G.source.app ⊤ a) := by
        exact NatTrans.naturality_apply G.source.c (homOfLE (le_top : Ab ≤ ⊤)).op a
      rw [h1, h2]
      have hf : R.presheaf.map (homOfLE (le_top : G.source ⁻¹ᵁ Ab ≤ ⊤)).op ≫
          R.presheaf.map (eqToHom hRb_eq.symm).op =
        R.presheaf.map (homOfLE (le_top : R.basicOpen (s₀ b.val) ≤ ⊤)).op := by
        rw [← R.presheaf.map_comp]
        exact congrArg R.presheaf.map (Subsingleton.elim _ _)
      exact ConcreteCategory.congr_hom hf (G.source.app ⊤ a)
    have htb_alg : ∀ a : Γ(A, ⊤), tb (algebraMap _ _ a) = algebraMap _ _ (t₀ a) := by
      intro a
      change (R.presheaf.map (eqToHom (hRb_eq_t.trans hRb_eq).symm).op)
          ((G.target.app Ab) ((A).presheaf.map (eqToHom hAb_eq).op
            ((A).presheaf.map (homOfLE le_top).op a))) =
        R.presheaf.map (homOfLE le_top).op (G.target.app ⊤ a)
      have h1 : (A).presheaf.map (eqToHom hAb_eq).op
          ((A).presheaf.map (homOfLE (le_top : (A).basicOpen b.val ≤ ⊤)).op a) =
          (A).presheaf.map (homOfLE (le_top : Ab ≤ ⊤)).op a := by
        rw [← CommRingCat.comp_apply, ← (A).presheaf.map_comp,
          show (homOfLE (le_top : (A).basicOpen b.val ≤ ⊤)).op ≫ (eqToHom hAb_eq).op =
            (homOfLE (le_top : Ab ≤ ⊤)).op from Subsingleton.elim _ _]
      have h2 : (G.target.app Ab) ((A).presheaf.map (homOfLE (le_top : Ab ≤ ⊤)).op a) =
          R.presheaf.map (homOfLE (le_top : G.target ⁻¹ᵁ Ab ≤ ⊤)).op (G.target.app ⊤ a) := by
        exact NatTrans.naturality_apply G.target.c (homOfLE (le_top : Ab ≤ ⊤)).op a
      rw [h1, h2]
      have hf : R.presheaf.map (homOfLE (le_top : G.target ⁻¹ᵁ Ab ≤ ⊤)).op ≫
          R.presheaf.map (eqToHom (hRb_eq_t.trans hRb_eq).symm).op =
        R.presheaf.map (homOfLE (le_top : R.basicOpen (s₀ b.val) ≤ ⊤)).op := by
        rw [← R.presheaf.map_comp]
        exact congrArg R.presheaf.map (Subsingleton.elim _ _)
      exact ConcreteCategory.congr_hom hf (G.target.app ⊤ a)
    obtain ⟨c, k, hck⟩ := hloc_eq s₀ t₀ b sb tb hsb_alg htb_alg σb' hsb_tb
    letI : Algebra (↥B) Γ(Spec (.of ↥B), PrimeSpectrum.basicOpen b) :=
      StructureSheaf.openAlgebra (↥B) (op (PrimeSpectrum.basicOpen b))
    letI : IsLocalization.Away b Γ(Spec (.of ↥B), PrimeSpectrum.basicOpen b) :=
      StructureSheaf.IsLocalization.to_basicOpen (↥B) b
    let t_spec : Γ(Spec (.of ↥B), PrimeSpectrum.basicOpen b) :=
      IsLocalization.mk' (M := Submonoid.powers b)
        (Γ(Spec (.of ↥B), PrimeSpectrum.basicOpen b)) c
        ⟨b ^ k, ⟨k, rfl⟩⟩
    let t_Ub : Γ(U, Ub) := d.hom.app (PrimeSpectrum.basicOpen b) t_spec
    refine ⟨f.app Ub t_Ub, ?_⟩
    -- Step A: Show `(qq).app Ub t_Ub = σb` via `q0 = qq ≫ d.hom` and `IsUnit (algebraMap b^k)`.
    let hAb_q0 : Ab = q0 ⁻¹ᵁ (PrimeSpectrum.basicOpen b : (Spec (.of ↥B)).Opens) := by
      ext a; exact Iff.of_eq (congrArg (· ∈ (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum ↥B)))
        (congrArg (fun m : A ⟶ Spec (.of ↥B) => m.base a) hq0_eq.symm))
    have hq0_alg : ∀ x : ↥B,
        (A).presheaf.map (eqToHom hAb_eq.symm).op
          ((A).presheaf.map (eqToHom hAb_q0).op
            (q0.app (PrimeSpectrum.basicOpen b) (algebraMap (↥B) _ x))) =
        algebraMap Γ(A, ⊤) Γ(A, (A).basicOpen b.val) x.val := by
      intro x
      have htop_x : q0.appTop ((Scheme.ΓSpecIso (.of ↥B)).inv x) = x.val := by
        change ((Spec.map (CommRingCat.ofHom B.subtype)).appTop ≫ (A).isoSpec.hom.appTop)
            ((Scheme.ΓSpecIso (.of ↥B)).inv x) = x.val
        rw [CommRingCat.comp_apply]
        have h1 : (Spec.map (CommRingCat.ofHom B.subtype)).appTop ((Scheme.ΓSpecIso (.of ↥B)).inv x) =
            (Scheme.ΓSpecIso (.of Γ(A, ⊤))).inv x.val := by
          have hn' : (Scheme.ΓSpecIso (.of ↥B)).inv ≫ (Spec.map (CommRingCat.ofHom B.subtype)).appTop =
              CommRingCat.ofHom B.subtype ≫ (Scheme.ΓSpecIso (.of Γ(A, ⊤))).inv :=
            (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom B.subtype)).symm
          exact congrArg (fun m => m x) hn'
        rw [h1]
        have h := Scheme.toSpecΓ_appTop (A)
        rw [show (A).isoSpec.hom = (A).toSpecΓ from rfl, h]
        exact Iso.inv_hom_id_apply (Scheme.ΓSpecIso (.of Γ(A, ⊤))) x.val
      have hnat_x := NatTrans.naturality_apply q0.c
        (homOfLE (le_top : (PrimeSpectrum.basicOpen b : (Spec (.of ↥B)).Opens) ≤ ⊤)).op
        ((Scheme.ΓSpecIso (.of ↥B)).inv x)
      have halg_spec : algebraMap (↥B) Γ(Spec (.of ↥B), PrimeSpectrum.basicOpen b) x =
          (Spec (.of ↥B)).presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso (.of ↥B)).inv x) := rfl
      have hnat_x' : q0.app (PrimeSpectrum.basicOpen b)
            ((Spec (.of ↥B)).presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso (.of ↥B)).inv x)) =
          (A).presheaf.map (homOfLE le_top).op (q0.appTop ((Scheme.ΓSpecIso (.of ↥B)).inv x)) :=
        hnat_x
      rw [halg_spec, hnat_x', htop_x]
      change (A).presheaf.map (eqToHom hAb_eq.symm).op
          ((A).presheaf.map (eqToHom hAb_q0).op
            ((A).presheaf.map (homOfLE (le_top : q0 ⁻¹ᵁ (PrimeSpectrum.basicOpen b) ≤ ⊤)).op x.val)) =
        (A).presheaf.map (homOfLE (le_top : (A).basicOpen b.val ≤ ⊤)).op x.val
      have hf : (A).presheaf.map (homOfLE (le_top : q0 ⁻¹ᵁ (PrimeSpectrum.basicOpen b) ≤ ⊤)).op ≫
          (A).presheaf.map (eqToHom hAb_q0).op ≫
          (A).presheaf.map (eqToHom hAb_eq.symm).op =
        (A).presheaf.map (homOfLE (le_top : (A).basicOpen b.val ≤ ⊤)).op := by
        simp only [← (A).presheaf.map_comp]
        exact congrArg (A).presheaf.map (Subsingleton.elim _ _)
      exact ConcreteCategory.congr_hom hf x.val
    let resAb : Γ(Spec (.of ↥B), PrimeSpectrum.basicOpen b) →+* Γ(A, (A).basicOpen b.val) :=
      ((A).presheaf.map (eqToHom hAb_eq.symm).op).hom.comp
        (((A).presheaf.map (eqToHom hAb_q0).op).hom.comp
          (q0.app (PrimeSpectrum.basicOpen b)).hom)
    have hres_t_eq : resAb t_spec =
        (A).presheaf.map (eqToHom hAb_eq.symm).op ((qq).app Ub t_Ub) := by
      dsimp only [resAb, t_Ub, RingHom.comp_apply]
      congr 1
      have hcongr_app : ∀ {X Y : Scheme.{u}} {g₁ g₂ : X ⟶ Y} (_h : g₁ = g₂)
          (U₀ : Y.Opens) (x : Γ(Y, U₀)) {V : X.Opens} (e₁ : V = g₁ ⁻¹ᵁ U₀) (e₂ : V = g₂ ⁻¹ᵁ U₀),
          X.presheaf.map (eqToHom e₁).op (g₁.app U₀ x) =
            X.presheaf.map (eqToHom e₂).op (g₂.app U₀ x) := by
        rintro X Y g₁ _ rfl U₀ x V e₁ e₂; rfl
      have hqq_comp := hcongr_app hq0_eq (PrimeSpectrum.basicOpen b) t_spec hAb_q0 rfl
      have hqq_rhs : (A).presheaf.map (eqToHom (rfl : (qq ≫ d.hom) ⁻¹ᵁ PrimeSpectrum.basicOpen b = _)).op
            ((qq ≫ d.hom).app (PrimeSpectrum.basicOpen b) t_spec) =
          (qq).app Ub (d.hom.app (PrimeSpectrum.basicOpen b) t_spec) := by
        rw [eqToHom_refl, op_id, (A).presheaf.map_id, CommRingCat.id_apply]
        rfl
      exact hqq_comp.trans hqq_rhs
    have hqq_eq_σb : (qq).app Ub t_Ub = σb := by
      have hmul : algebraMap Γ(A, ⊤) Γ(A, (A).basicOpen b.val) (b.val ^ k) * resAb t_spec =
          algebraMap Γ(A, ⊤) Γ(A, (A).basicOpen b.val) (b.val ^ k) * σb' := by
        have h1 : resAb (algebraMap (↥B) _ (b ^ k) * t_spec) =
            resAb (algebraMap (↥B) _ c) := by
          congr 1
          exact IsLocalization.mk'_spec' (M := Submonoid.powers b)
            (Γ(Spec (.of ↥B), PrimeSpectrum.basicOpen b)) c ⟨b ^ k, ⟨k, rfl⟩⟩
        rw [map_mul] at h1
        have hb_eq : resAb (algebraMap (↥B) _ (b ^ k)) =
            algebraMap Γ(A, ⊤) Γ(A, (A).basicOpen b.val) (b.val ^ k) := hq0_alg (b ^ k)
        have hc_eq : resAb (algebraMap (↥B) _ c) =
            algebraMap Γ(A, ⊤) Γ(A, (A).basicOpen b.val) c.val := hq0_alg c
        rw [hb_eq, hc_eq] at h1
        rw [h1, hck]
      have hu : IsUnit (algebraMap Γ(A, ⊤) Γ(A, (A).basicOpen b.val) (b.val ^ k)) := by
        rw [map_pow]
        exact (IsLocalization.Away.algebraMap_isUnit b.val).pow k
      have hcancel := hu.mul_left_cancel hmul
      rw [hres_t_eq] at hcancel
      have hinv := congrArg ((A).presheaf.map (eqToHom hAb_eq).op) hcancel
      have hcomp : (A).presheaf.map (eqToHom hAb_eq.symm).op ≫
          (A).presheaf.map (eqToHom hAb_eq).op = 𝟙 _ := by
        rw [← (A).presheaf.map_comp,
          show (eqToHom hAb_eq.symm).op ≫ (eqToHom hAb_eq).op = 𝟙 _ from Subsingleton.elim _ _,
          (A).presheaf.map_id]
      have hinv' : (qq).app Ub t_Ub = (A).presheaf.map (eqToHom hAb_eq).op σb' := by
        simpa only [← CommRingCat.comp_apply, Category.assoc, hcomp, Category.comp_id,
          CommRingCat.id_apply] using hinv
      have hcomp2 : (A).presheaf.map (eqToHom hAb_eq.symm).op ≫
          (A).presheaf.map (eqToHom hAb_eq).op = 𝟙 _ := hcomp
      calc (qq).app Ub t_Ub
          = (A).presheaf.map (eqToHom hAb_eq).op σb' := hinv'
        _ = σb := by
            dsimp only [σb']
            rw [← CommRingCat.comp_apply, hcomp2, CommRingCat.id_apply]
    -- Step B: Pull back along `π` using `hσb` and `hfac : q ≫ f = π ≫ qq`.
    have hfac_app : ∀ {X Y : Scheme.{u}} {g₁ g₂ : X ⟶ Y} (_h : g₁ = g₂)
        (U₀ : Y.Opens) (x : Γ(Y, U₀)) {V : X.Opens} (e₁ : V = g₁ ⁻¹ᵁ U₀) (e₂ : V = g₂ ⁻¹ᵁ U₀),
        X.presheaf.map (eqToHom e₁).op (g₁.app U₀ x) =
          X.presheaf.map (eqToHom e₂).op (g₂.app U₀ x) := by
      rintro X Y g₁ _ rfl U₀ x V e₁ e₂; rfl
    have hpull := hfac_app hfac Ub t_Ub rfl hπi_pre.symm
    have hpull_rhs : (π ≫ qq).app Ub t_Ub = (π).app Ab ((qq).app Ub t_Ub) := by
      rw [Scheme.Hom.comp_app]; rfl
    rw [hpull_rhs, hqq_eq_σb] at hpull
    have hσb_r : (P).presheaf.map (eqToHom hπi_pre.symm).op ((π).app Ab σb) =
        (P).presheaf.map (homOfLE (show q ⁻¹ᵁ Db ≤ q ⁻¹ᵁ W from fun p hp => hbW hp)).op σ₀ := by
      rw [hσb, ← CommRingCat.comp_apply, ← (P).presheaf.map_comp]
      exact ConcreteCategory.congr_hom (congrArg (P).presheaf.map (Subsingleton.elim _ _)) σ₀
    have hpull_lhs : (P).presheaf.map (eqToHom (rfl : (q ≫ f) ⁻¹ᵁ Ub = _)).op
          ((q ≫ f).app Ub t_Ub) = q.app Db (f.app Ub t_Ub) := by
      rw [eqToHom_refl, op_id, (P).presheaf.map_id, CommRingCat.id_apply,
        Scheme.Hom.comp_app]
      rfl
    rw [hpull_lhs] at hpull
    exact hpull.trans hσb_r
  -- Glue the local sections `tb` across the open cover of `W`.
  have hcov : W ≤ ⨆ v : W,
      f ⁻¹ᵁ (d.hom ⁻¹ᵁ (PrimeSpectrum.basicOpen (Classical.choose (hloc_open v.val v.property)) :
        (Spec (.of ↥B)).Opens)) := by
    intro v hv
    exact TopologicalSpace.Opens.mem_iSup.mpr
      ⟨⟨v, hv⟩, (Classical.choose_spec (hloc_open v hv)).1⟩
  let Dfam : W → V.Opens := fun v =>
    f ⁻¹ᵁ (d.hom ⁻¹ᵁ (PrimeSpectrum.basicOpen (Classical.choose (hloc_open v.val v.property)) :
      (Spec (.of ↥B)).Opens))
  have hDfam_le : ∀ v : W, Dfam v ≤ W :=
    fun v => hDb_le_W _ (Classical.choose_spec (hloc_open v.val v.property)).2
  let sfam : ∀ v : W, Γ(V, Dfam v) := fun v =>
    Classical.choose (hlocal_sec (Classical.choose (hloc_open v.val v.property))
      (Classical.choose_spec (hloc_open v.val v.property)).2)
  have hcompat : TopCat.Presheaf.IsCompatible V.presheaf Dfam sfam := by
    intro v₁ v₂
    apply hqapp_inj
    have h1 := Classical.choose_spec
      (hlocal_sec (Classical.choose (hloc_open v₁.val v₁.property))
        (Classical.choose_spec (hloc_open v₁.val v₁.property)).2)
    have h2 := Classical.choose_spec
      (hlocal_sec (Classical.choose (hloc_open v₂.val v₂.property))
        (Classical.choose_spec (hloc_open v₂.val v₂.property)).2)
    have hnat₁ : q.app (Dfam v₁ ⊓ Dfam v₂)
          (V.presheaf.map (TopologicalSpace.Opens.infLELeft (Dfam v₁) (Dfam v₂)).op (sfam v₁)) =
        (P).presheaf.map (homOfLE (show q ⁻¹ᵁ (Dfam v₁ ⊓ Dfam v₂) ≤ q ⁻¹ᵁ Dfam v₁ from
          fun p hp => hp.1)).op (q.app (Dfam v₁) (sfam v₁)) :=
      congrArg (fun m => m (sfam v₁))
        (q.c.naturality (TopologicalSpace.Opens.infLELeft (Dfam v₁) (Dfam v₂)).op)
    have hnat₂ : q.app (Dfam v₁ ⊓ Dfam v₂)
          (V.presheaf.map (TopologicalSpace.Opens.infLERight (Dfam v₁) (Dfam v₂)).op (sfam v₂)) =
        (P).presheaf.map (homOfLE (show q ⁻¹ᵁ (Dfam v₁ ⊓ Dfam v₂) ≤ q ⁻¹ᵁ Dfam v₂ from
          fun p hp => hp.2)).op (q.app (Dfam v₂) (sfam v₂)) :=
      congrArg (fun m => m (sfam v₂))
        (q.c.naturality (TopologicalSpace.Opens.infLERight (Dfam v₁) (Dfam v₂)).op)
    change q.app (Dfam v₁ ⊓ Dfam v₂)
        (V.presheaf.map (TopologicalSpace.Opens.infLELeft (Dfam v₁) (Dfam v₂)).op (sfam v₁)) =
      q.app (Dfam v₁ ⊓ Dfam v₂)
        (V.presheaf.map (TopologicalSpace.Opens.infLERight (Dfam v₁) (Dfam v₂)).op (sfam v₂))
    rw [hnat₁, hnat₂, h1, h2]
    dsimp only [σ₀]
    simp only [← CommRingCat.comp_apply, Category.assoc, ← Functor.map_comp]
    rfl
  obtain ⟨t, ht, -⟩ := TopCat.Sheaf.existsUnique_gluing' V.sheaf Dfam W
    (fun v => homOfLE (hDfam_le v)) hcov sfam hcompat
  refine ⟨t, ?_⟩
  have hF : (P).presheaf.IsSheaf := (P).IsSheaf
  refine TopCat.Presheaf.IsSheaf.section_ext hF fun p hp => ?_
  let v : W := ⟨q.base p, hp⟩
  refine ⟨q ⁻¹ᵁ Dfam v, fun p' hp' => hDfam_le v hp',
    (Classical.choose_spec (hloc_open v.val v.property)).1, ?_⟩
  have hnat := congrArg (fun m => m t) (q.c.naturality (homOfLE (hDfam_le v)).op)
  have hnat' : (P).presheaf.map (homOfLE (show q ⁻¹ᵁ Dfam v ≤ q ⁻¹ᵁ W from
        fun p' hp' => hDfam_le v hp')).op (q.app W t) =
      q.app (Dfam v) (V.presheaf.map (homOfLE (hDfam_le v)).op t) := hnat.symm
  have hht : V.presheaf.map (homOfLE (hDfam_le v)).op t = sfam v := ht v
  calc (P).presheaf.map (homOfLE (show q ⁻¹ᵁ Dfam v ≤ q ⁻¹ᵁ W from
          fun p' hp' => hDfam_le v hp')).op (q.app W t)
      = q.app (Dfam v) (V.presheaf.map (homOfLE (hDfam_le v)).op t) := hnat'
    _ = q.app (Dfam v) (sfam v) := by rw [hht]
    _ = (P).presheaf.map (homOfLE (show q ⁻¹ᵁ Dfam v ≤ q ⁻¹ᵁ W from
          fun p' hp' => hDfam_le v hp')).op σ₀ :=
        Classical.choose_spec
          (hlocal_sec (Classical.choose (hloc_open v.val v.property))
            (Classical.choose_spec (hloc_open v.val v.property)).2)

/-- The second open immersion for the pairwise overlap coarse scheme: given the
saturated presentation, the coarse-spec identification and saturation on the `j`
side, and the open overlap scheme `V i j` over `U i` with its atlas cover `q i j`
from `P i j`, there is an open immersion `g i j : V i j ⟶ U j` compatible with the
atlas. -/
@[blueprint "glue_well_nigh_affine_coarse_spaces_relation_chart_coarse_exists_glued_scheme_overlap_pair_open_second_immersion"]
theorem glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPairOpenSecondImmersion
    (X W' W'' : StackInGroupoids.{u})
    (f' : StackInGroupoids.Hom W' X) (f'' : StackInGroupoids.Hom W'' X)
    (S : Scheme.{u})
    (s : StackInGroupoids.Hom (schemeStack S) (twoFibreProductStack f' f''))
    (hsrep : ∀ (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack f' f'')),
      ∃ (R : SpaceRep s t) (Z : Scheme.{u}) (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (K : Type u) (A : K → Scheme.{u}) (hA : ∀ k, IsAffine (A k)) (ι : ∀ k, A k ⟶ S)
    (hιopen : ∀ k, IsOpenImmersion (ι k))
    (hιcov : ∀ x : S.carrier, ∃ k, ∃ y : (A k).carrier, (ι k).base y = x)
    (hsat : ∀ k (T : Scheme.{u}) (u₁ u₂ : T ⟶ S),
      Nonempty
        ((((ofPresheafHom (yoneda.map u₁)).vcomp s).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T))) ≅
          (((ofPresheafHom (yoneda.map u₂)).vcomp s).app
            ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (𝟙 T)))) →
      ((∃ w : T ⟶ A k, w ≫ ι k = u₁) ↔ ∃ w : T ⟶ A k, w ≫ ι k = u₂))
    (O : K → StackInGroupoids.{u})
    (o : ∀ k, StackInGroupoids.Hom (O k) (twoFibreProductStack f' f''))
    (a : ∀ k, StackInGroupoids.Hom (schemeStack (A k)) (O k))
    (hcart : ∀ k, HodgeAtoms.Stack.IsTwoCartesian (C := schemeStack S) (a k)
      (ofPresheafHom (yoneda.map (ι k))) (o k) s)
    (hopen : ∀ k (T : Scheme.{u})
      (t : StackInGroupoids.Hom (schemeStack T) (twoFibreProductStack f' f'')),
      ∃ (R : SpaceRep (o k) t) (Z : Scheme.{u})
        (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧ IsOpenImmersion p)
    (hfin : ∀ k (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) (O k)),
      ∃ (R : SpaceRep (a k) t) (Z : Scheme.{u})
        (e : yoneda.obj Z ≅ R.space) (p : Z ⟶ T),
        e.hom ≫ R.toBase = yoneda.map p ∧
        IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p)
    (U : K → Scheme.{u})
    (w : ∀ k, StackInGroupoids.Hom (O k) (schemeStack (U k)))
    (hwinit : ∀ k (A' : AlgSpace.{u})
      (h : StackInGroupoids.Hom (O k) (ofAlgSpace A')),
      ∃! d : AlgSpace.ofScheme.obj (U k) ⟶ A',
        Nonempty (Pseudofunctor.StrongTrans.Modification
          ((w k).vcomp (HodgeAtoms.Stack.ofPresheafHom d.hom)) h))
    (qq : ∀ k, A k ⟶ U k)
    (hqq : ∀ k, pt (yoneda.obj (U k))
        (((w k).app ⟨op (A k)⟩).toFunctor.obj
          (((a k).app ⟨op (A k)⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 (A k)))))) = qq k)
    (hW : ∀ k, IsAlgebraicStack (O k))
    (hC1 : ∀ k, ∃ (R : Scheme.{u}) (G : AffineSchemeGroupoid (A k) R)
      (d : U k ≅ Spec (.of ↥(G.source.appTop.hom.eqLocus G.target.appTop.hom))),
      qq k ≫ d.hom =
        (A k).isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
          (Subring.subtype (G.source.appTop.hom.eqLocus G.target.appTop.hom))) ∧
      IsIntegralHom (qq k) ∧ Surjective (qq k) ∧
      (∀ O : (U k).Opens, Function.Injective ((qq k).app O)) ∧
      IsAffine (U k) ∧
      IsFinite G.source ∧ Flat G.source ∧ LocallyOfFinitePresentation G.source ∧
      Surjective G.source ∧
      IsFinite G.target ∧ Flat G.target ∧ LocallyOfFinitePresentation G.target ∧
      Surjective G.target ∧ IsAffine R ∧
      ∃ (Rrep : SpaceRep (a k) (a k)) (ε : yoneda.obj R ≅ Rrep.space),
        ε.hom ≫ Rrep.toSource = yoneda.map G.source ∧
        ε.hom ≫ Rrep.toBase = yoneda.map G.target ∧
        (∀ x : (A k).carrier, Function.Injective ((qq k).stalkMap x)))
    (P : K → K → Scheme.{u}) (πi : ∀ i j, P i j ⟶ A i) (πj : ∀ i j, P i j ⟶ A j)
    (hfac : ∀ i j, πi i j ≫ ι i = πj i j ≫ ι j)
    (huniv : ∀ i j (T : Scheme.{u}) (ti : T ⟶ A i) (tj : T ⟶ A j),
      ti ≫ ι i = tj ≫ ι j →
      ∃! u : T ⟶ P i j, u ≫ πi i j = ti ∧ u ≫ πj i j = tj)
    (hatlas : ∀ i j, ∃ (zi : (O i).toSchPseudofunctor.obj ⟨op (P i j)⟩)
      (zj : (O j).toSchPseudofunctor.obj ⟨op (P i j)⟩)
      (_e : ((o i).app ⟨op (P i j)⟩).toFunctor.obj zi ≅
        ((o j).app ⟨op (P i j)⟩).toFunctor.obj zj),
      pt (yoneda.obj (U i)) (((w i).app ⟨op (P i j)⟩).toFunctor.obj zi) =
        πi i j ≫ qq i ∧
      pt (yoneda.obj (U j)) (((w j).app ⟨op (P i j)⟩).toFunctor.obj zj) =
        πj i j ≫ qq j ∧
      zi = ((a i).app ⟨op (P i j)⟩).toFunctor.obj
        (ULift.up (Discrete.mk (πi i j))) ∧
      zj = ((a j).app ⟨op (P i j)⟩).toFunctor.obj
        (ULift.up (Discrete.mk (πj i j)))) :
    ∀ (i j : K) (V : Scheme.{u}) (f : V ⟶ U i) (q : P i j ⟶ V),
      IsOpenImmersion f → Surjective q →
      (∀ x, Function.Injective (q.stalkMap x)) → q ≫ f = πi i j ≫ qq i →
      (∀ x y : (A j).carrier, (qq j).base y = (qq j).base x →
        (y ∈ Set.range (πj i j).base ↔ x ∈ Set.range (πj i j).base)) →
      ∃ g : V ⟶ U j, IsOpenImmersion g ∧ q ≫ g = πj i j ≫ qq j := by
  classical
  have hπ := glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPairOpenProjectionsOpen
    S K A ι hιopen P πi πj hfac huniv
  have hsat2 := glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPairOpenSaturation
    X W' W'' f' f'' S s K A hA ι hιopen hsat O o a hcart hfin U w hwinit qq hqq hW
    (fun k => by
      obtain ⟨_, _, _, -, -, -, -, haff, -⟩ := hC1 k
      exact haff)
    P πi πj hfac huniv
  intro i j V f q hf hqsurj hqstalk hfac1 hsat_j
  haveI := hf
  haveI := (hπ i j).1
  haveI := (hπ i j).2
  haveI := hqsurj
  obtain ⟨Ri, Gi, di, hqq_di, hint_i, hsurj_i, happ_i, haff_i,
    hsFin_i, hsFlat_i, hsLfp_i, hsSurj_i,
    htFin_i, htFlat_i, htLfp_i, htSurj_i, hRi_aff,
    Rrep_i, ε_i, hs_id_i, ht_id_i, hstalk_i⟩ := hC1 i
  obtain ⟨Rj, Gj, dj, hqq_dj, hint_j, hsurj_j, happ_j, haff_j,
    hsFin_j, hsFlat_j, hsLfp_j, hsSurj_j,
    htFin_j, htFlat_j, htLfp_j, htSurj_j, hRj_aff,
    Rrep_j, ε_j, hs_id_j, ht_id_j, hstalk_j⟩ := hC1 j
  have hsat_i := (hsat2 i j).1
  -- Step 1: Helper for `pt` of `(a k) ≫ (w k)` pulling back along scheme maps.
  have hptq : ∀ k (T : Scheme.{u}) (t : T ⟶ A k),
      pt (yoneda.obj (U k))
          (((w k).app ⟨op T⟩).toFunctor.obj
            (((a k).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk t)))) =
        t ≫ qq k := by
    intro k T t
    let eta := (a k).vcomp (w k)
    let phi : T ⟶ U k := t ≫ pt (yoneda.obj (U k))
      ((((a k).vcomp (w k)).app ⟨op (A k)⟩).toFunctor.obj
        (ULift.up (Discrete.mk (𝟙 (A k)))))
    have hNat : ((eta.app ⟨op T⟩).toFunctor.obj
          (((schemeStack (A k)).toSchPseudofunctor.map t.op.toLoc).toFunctor.obj
            (show (schemeStack (A k)).toSchPseudofunctor.obj ⟨op (A k)⟩ from
              ULift.up (Discrete.mk (𝟙 (A k)))))) ≅
        (((schemeStack (U k)).toSchPseudofunctor.map t.op.toLoc).toFunctor.obj
          ((eta.app ⟨op (A k)⟩).toFunctor.obj
            (show (schemeStack (A k)).toSchPseudofunctor.obj ⟨op (A k)⟩ from
              ULift.up (Discrete.mk (𝟙 (A k)))))) :=
      (Cat.Hom.toNatIso (eta.naturality t.op.toLoc)).app _
    have hF : ((schemeStack (A k)).toSchPseudofunctor.map t.op.toLoc).toFunctor.obj
          (show (schemeStack (A k)).toSchPseudofunctor.obj ⟨op (A k)⟩ from
            ULift.up (Discrete.mk (𝟙 (A k)))) =
        (show (schemeStack (A k)).toSchPseudofunctor.obj ⟨op T⟩ from
          ULift.up (Discrete.mk t)) := by
      apply ULift.ext
      apply CategoryTheory.Discrete.ext
      show (yoneda.obj (A k)).map (Opposite.op t) (𝟙 (A k)) = t
      simp
    have hG : ((schemeStack (U k)).toSchPseudofunctor.map t.op.toLoc).toFunctor.obj
          ((eta.app ⟨op (A k)⟩).toFunctor.obj
            (show (schemeStack (A k)).toSchPseudofunctor.obj ⟨op (A k)⟩ from
              ULift.up (Discrete.mk (𝟙 (A k))))) =
        (show (schemeStack (U k)).toSchPseudofunctor.obj ⟨op T⟩ from
          ULift.up (Discrete.mk phi)) := by
      apply ULift.ext
      apply CategoryTheory.Discrete.ext
      show (yoneda.obj (U k)).map (Opposite.op t)
          (pt (yoneda.obj (U k))
            ((((a k).vcomp (w k)).app ⟨op (A k)⟩).toFunctor.obj
              (ULift.up (Discrete.mk (𝟙 (A k)))))) = phi
      simp [phi]
    rw [hF, hG] at hNat
    have h := hom_eq (yoneda.obj (U k)) hNat.hom
    have hqq' : pt (yoneda.obj (U k))
        ((eta.app ⟨op (A k)⟩).toFunctor.obj
          (ULift.up (Discrete.mk (𝟙 (A k))))) = qq k := hqq k
    have hphi : phi = t ≫ qq k := by
      show t ≫ pt (yoneda.obj (U k))
          ((eta.app ⟨op (A k)⟩).toFunctor.obj
            (ULift.up (Discrete.mk (𝟙 (A k))))) = t ≫ qq k
      exact congrArg (t ≫ ·) hqq'
    have hR : pt (yoneda.obj (U k)) (ULift.up (Discrete.mk phi)) = t ≫ qq k := hphi
    calc pt (yoneda.obj (U k))
            (((w k).app ⟨op T⟩).toFunctor.obj
              (((a k).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk t))))
        = pt (yoneda.obj (U k))
            ((eta.app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk t))) := rfl
      _ = pt (yoneda.obj (U k)) (ULift.up (Discrete.mk phi)) := h
      _ = t ≫ qq k := hR
  -- Step 2: Symmetric open subscheme `V'` of `U j` and factorization `q' : P i j ⟶ V'`.
  have hopenrange_j : IsOpen (Set.range ((πj i j ≫ qq j).base)) := by
    have h := glue_wellNighAffine_coarseSpaces_relationChartCoarseExistsGluedSchemeOverlapPairOpenSaturatedImage
      hint_j hsurj_j (IsOpenImmersion.isOpen_range (πj i j))
      (fun x y hxy => hsat_j x y hxy)
    simpa only [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp] using h
  let Ov' : (U j).Opens := ⟨Set.range ((πj i j ≫ qq j).base), hopenrange_j⟩
  let Vj : Scheme.{u} := Ov'.toScheme
  let fj : Vj ⟶ U j := Ov'.ι
  haveI : IsOpenImmersion fj := inferInstance
  have hfrange' : Set.range fj.base = Set.range ((πj i j ≫ qq j).base) := by
    ext z
    constructor
    · rintro ⟨⟨z, hz⟩, rfl⟩; exact hz
    · intro hz; exact ⟨⟨z, hz⟩, rfl⟩
  let qj : P i j ⟶ Vj :=
    IsOpenImmersion.lift fj (πj i j ≫ qq j) (le_of_eq hfrange'.symm)
  have hfac2 : qj ≫ fj = πj i j ≫ qq j := IsOpenImmersion.lift_fac ..
  have hqjsurj : Surjective qj := by
    refine ⟨fun v => ?_⟩
    obtain ⟨p, hp⟩ := v.property
    refine ⟨p, Subtype.ext ?_⟩
    have h1 : fj.base (qj.base p) = (πj i j ≫ qq j).base p :=
      congrArg (fun m : P i j ⟶ U j => m.base p) hfac2
    exact h1.trans hp
  have hqjstalk : ∀ x, Function.Injective (qj.stalkMap x) := by
    intro x
    have hcompinj : Function.Injective ((πj i j ≫ qq j).stalkMap x) := by
      rw [Scheme.Hom.stalkMap_comp]
      intro a b hab
      change ((πj i j).stalkMap x) (((qq j).stalkMap ((πj i j).base x)) a) =
        ((πj i j).stalkMap x) (((qq j).stalkMap ((πj i j).base x)) b) at hab
      have hpj : Function.Injective ((πj i j).stalkMap x) :=
        (ConcreteCategory.bijective_of_isIso ((πj i j).stalkMap x)).1
      exact hstalk_j _ (hpj hab)
    have hcong := Scheme.Hom.stalkMap_congr_hom (qj ≫ fj) (πj i j ≫ qq j) hfac2 x
    have hcompinj2 : Function.Injective ((qj ≫ fj).stalkMap x) := by
      intro u v huv
      have h1 : (qj ≫ fj).stalkMap x u =
          ((πj i j ≫ qq j).stalkMap x)
            (((U j).presheaf.stalkCongr (Inseparable.of_eq
              (congrArg (fun m : P i j ⟶ U j => m.base x) hfac2))).hom u) := by
        simpa only [CommRingCat.comp_apply] using
          congrArg (fun m => m u) hcong
      have h2 : (qj ≫ fj).stalkMap x v =
          ((πj i j ≫ qq j).stalkMap x)
            (((U j).presheaf.stalkCongr (Inseparable.of_eq
              (congrArg (fun m : P i j ⟶ U j => m.base x) hfac2))).hom v) := by
        simpa only [CommRingCat.comp_apply] using
          congrArg (fun m => m v) hcong
      have heq := hcompinj (h1.symm.trans (huv.trans h2))
      exact (ConcreteCategory.bijective_of_isIso _).1 heq
    intro a b hab
    have hbij : Function.Bijective (fj.stalkMap (qj.base x)) :=
      ConcreteCategory.bijective_of_isIso _
    obtain ⟨a', ha'⟩ := hbij.2 a
    obtain ⟨b', hb'⟩ := hbij.2 b
    have hkey : a' = b' := by
      apply hcompinj2
      rw [Scheme.Hom.stalkMap_comp]
      change (qj.stalkMap x) (fj.stalkMap (qj.base x) a') =
        (qj.stalkMap x) (fj.stalkMap (qj.base x) b')
      rw [ha', hb', hab]
    rw [← ha', ← hb', hkey]
  -- Step 3: `q` and `qj` are closed maps, hence topological quotient maps.
  have hclosed_q : IsClosedMap q.base := by
    intro Z hZ
    haveI := hint_i
    haveI : UniversallyClosed (qq i) := inferInstance
    let Z0 : Set (A i).carrier := closure ((πi i j).base '' Z)
    have hqqZ0 : IsClosed ((qq i).base '' Z0) := (qq i).isClosedMap Z0 isClosed_closure
    have heq : q.base '' Z = f.base ⁻¹' ((qq i).base '' Z0) := by
      ext v
      constructor
      · rintro ⟨p, hpZ, rfl⟩
        refine ⟨(πi i j).base p, subset_closure ⟨p, hpZ, rfl⟩, ?_⟩
        exact (congrArg (fun m : P i j ⟶ U i => m.base p) hfac1).symm
      · rintro ⟨a, haZ0, hav⟩
        obtain ⟨p, hpv⟩ := hqsurj.surj v
        have haq : (qq i).base a = (qq i).base ((πi i j).base p) := by
          rw [hav, ← hpv]
          exact congrArg (fun m : P i j ⟶ U i => m.base p) hfac1
        have harange : a ∈ Set.range (πi i j).base :=
          (hsat_i ((πi i j).base p) a haq).mpr ⟨p, rfl⟩
        obtain ⟨p', rfl⟩ := harange
        have hp'Z : p' ∈ Z := by
          have hemb : Topology.IsInducing (πi i j).base := (πi i j).isOpenEmbedding.isInducing
          have hmem : p' ∈ (πi i j).base ⁻¹' closure ((πi i j).base '' Z) := haZ0
          rw [← hemb.closure_eq_preimage_closure_image, hZ.closure_eq] at hmem
          exact hmem
        refine ⟨p', hp'Z, ?_⟩
        apply f.isOpenEmbedding.injective
        have h1 : f.base (q.base p') = (qq i).base ((πi i j).base p') :=
          congrArg (fun m : P i j ⟶ U i => m.base p') hfac1
        exact h1.trans hav
    rw [heq]
    exact hqqZ0.preimage f.continuous
  have hclosed_qj : IsClosedMap qj.base := by
    intro Z hZ
    haveI := hint_j
    haveI : UniversallyClosed (qq j) := inferInstance
    let Z0 : Set (A j).carrier := closure ((πj i j).base '' Z)
    have hqqZ0 : IsClosed ((qq j).base '' Z0) := (qq j).isClosedMap Z0 isClosed_closure
    have heq : qj.base '' Z = fj.base ⁻¹' ((qq j).base '' Z0) := by
      ext v
      constructor
      · rintro ⟨p, hpZ, rfl⟩
        refine ⟨(πj i j).base p, subset_closure ⟨p, hpZ, rfl⟩, ?_⟩
        exact (congrArg (fun m : P i j ⟶ U j => m.base p) hfac2).symm
      · rintro ⟨a, haZ0, hav⟩
        obtain ⟨p, hpv⟩ := hqjsurj.surj v
        have haq : (qq j).base a = (qq j).base ((πj i j).base p) := by
          rw [hav, ← hpv]
          exact congrArg (fun m : P i j ⟶ U j => m.base p) hfac2
        have harange : a ∈ Set.range (πj i j).base :=
          (hsat_j ((πj i j).base p) a haq).mpr ⟨p, rfl⟩
        obtain ⟨p', rfl⟩ := harange
        have hp'Z : p' ∈ Z := by
          have hemb : Topology.IsInducing (πj i j).base := (πj i j).isOpenEmbedding.isInducing
          have hmem : p' ∈ (πj i j).base ⁻¹' closure ((πj i j).base '' Z) := haZ0
          rw [← hemb.closure_eq_preimage_closure_image, hZ.closure_eq] at hmem
          exact hmem
        refine ⟨p', hp'Z, ?_⟩
        apply fj.isOpenEmbedding.injective
        have h1 : fj.base (qj.base p') = (qq j).base ((πj i j).base p') :=
          congrArg (fun m : P i j ⟶ U j => m.base p') hfac2
        exact h1.trans hav
    rw [heq]
    exact hqqZ0.preimage fj.continuous
  have hquot_q : Topology.IsQuotientMap q.base :=
    IsClosedMap.isQuotientMap hclosed_q q.continuous hqsurj.surj
  have hquot_qj : Topology.IsQuotientMap qj.base :=
    IsClosedMap.isQuotientMap hclosed_qj qj.continuous hqjsurj.surj
  -- Step 4: `o k` reflects isomorphisms over any scheme `T` (open immersions are monos).
  have hmon_o : ∀ (k : K) (T : Scheme.{u})
      (x y : (O k).toSchPseudofunctor.obj ⟨op T⟩),
      Nonempty (((o k).app ⟨op T⟩).toFunctor.obj x ≅
        ((o k).app ⟨op T⟩).toFunctor.obj y) →
      Nonempty (x ≅ y) := by
    intro k T x y ⟨α⟩
    let t := pointTrans (twoFibreProductStack f' f'').toSchPseudofunctor T
      (((o k).app ⟨op T⟩).toFunctor.obj y)
    obtain ⟨R, Z, e, p, hpeq, hpopen⟩ := hopen k T t
    haveI : IsOpenImmersion p := hpopen
    haveI : Mono p := IsOpenImmersion.le_monomorphisms p hpopen
    let idT : (schemeStack T).toSchPseudofunctor.obj ⟨op T⟩ := ULift.up (Discrete.mk (𝟙 T))
    let β : ((o k).app ⟨op T⟩).toFunctor.obj y ≅ (t.app ⟨op T⟩).toFunctor.obj idT :=
      (Cat.Hom.toNatIso ((twoFibreProductStack f' f'').toSchPseudofunctor.mapId ⟨op T⟩)).app
        (((o k).app ⟨op T⟩).toFunctor.obj y) |>.symm
    let c₁ : CategoricalPullback ((o k).app ⟨op T⟩).toFunctor (t.app ⟨op T⟩).toFunctor :=
      ⟨x, idT, α ≪≫ β⟩
    let c₂ : CategoricalPullback ((o k).app ⟨op T⟩).toFunctor (t.app ⟨op T⟩).toFunctor :=
      ⟨y, idT, β⟩
    let s₁ : T ⟶ Z := e.inv.app (op T) (R.pointOf c₁)
    let s₂ : T ⟶ Z := e.inv.app (op T) (R.pointOf c₂)
    have htoB : ∀ c : CategoricalPullback ((o k).app ⟨op T⟩).toFunctor (t.app ⟨op T⟩).toFunctor,
        R.toBase.app (op T) (R.pointOf c) = Pseudofunctor.ofPresheaf.objEquiv (op T) c.snd := by
      intro c
      rw [R.toBase_app]
      obtain ⟨e'⟩ := R.pointOf_eq_iff.mp (R.pointOf_objOf (R.pointOf c))
      exact Pseudofunctor.ofPresheaf.eq_of_hom (P := yoneda.obj T) e'.hom.snd
    have hs₁p : s₁ ≫ p = 𝟙 T := by
      have h1 : (yoneda.map p).app (op T) s₁ = R.toBase.app (op T) (R.pointOf c₁) := by
        rw [← hpeq]
        change R.toBase.app (op T) (e.hom.app (op T) (e.inv.app (op T) (R.pointOf c₁))) = _
        have hinv : e.hom.app (op T) (e.inv.app (op T) (R.pointOf c₁)) = R.pointOf c₁ := by
          have := congrArg (fun m => m.app (op T) (R.pointOf c₁)) e.inv_hom_id
          exact this
        rw [hinv]
      have h2 : (yoneda.map p).app (op T) s₁ = s₁ ≫ p := by simp
      rw [h2] at h1
      exact h1.trans (htoB c₁)
    have hs₂p : s₂ ≫ p = 𝟙 T := by
      have h1 : (yoneda.map p).app (op T) s₂ = R.toBase.app (op T) (R.pointOf c₂) := by
        rw [← hpeq]
        change R.toBase.app (op T) (e.hom.app (op T) (e.inv.app (op T) (R.pointOf c₂))) = _
        have hinv : e.hom.app (op T) (e.inv.app (op T) (R.pointOf c₂)) = R.pointOf c₂ := by
          have := congrArg (fun m => m.app (op T) (R.pointOf c₂)) e.inv_hom_id
          exact this
        rw [hinv]
      have h2 : (yoneda.map p).app (op T) s₂ = s₂ ≫ p := by simp
      rw [h2] at h1
      exact h1.trans (htoB c₂)
    have hs_eq : s₁ = s₂ := (cancel_mono p).mp (hs₁p.trans hs₂p.symm)
    have hpt_eq : R.pointOf c₁ = R.pointOf c₂ := by
      have := congrArg (fun s => e.hom.app (op T) s) hs_eq
      have hi₁ : e.hom.app (op T) s₁ = R.pointOf c₁ :=
        congrArg (fun m => m.app (op T) (R.pointOf c₁)) e.inv_hom_id
      have hi₂ : e.hom.app (op T) s₂ = R.pointOf c₂ :=
        congrArg (fun m => m.app (op T) (R.pointOf c₂)) e.inv_hom_id
      rw [hi₁, hi₂] at this
      exact this
    obtain ⟨ec⟩ := R.pointOf_eq_iff.mp hpt_eq
    exact ⟨⟨ec.hom.fst, ec.inv.fst, congrArg (·.fst) ec.hom_inv_id,
      congrArg (·.fst) ec.inv_hom_id⟩⟩
  -- Step 5: Pulling back `hatlas i j` identifies isomorphisms of `a_i` and `a_j` over `P i j`.
  have heq_a : ∀ (T : Scheme.{u}) (t₁ t₂ : T ⟶ P i j),
      Nonempty (((a i).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (t₁ ≫ πi i j))) ≅
        ((a i).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (t₂ ≫ πi i j)))) ↔
      Nonempty (((a j).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (t₁ ≫ πj i j))) ≅
        ((a j).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (t₂ ≫ πj i j)))) := by
    intro T t₁ t₂
    obtain ⟨zi, zj, eij, -, -, hzi, hzj⟩ := hatlas i j
    have hpull : ∀ (t : T ⟶ P i j),
        Nonempty (((o i).app ⟨op T⟩).toFunctor.obj
            (((a i).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (t ≫ πi i j)))) ≅
          ((o j).app ⟨op T⟩).toFunctor.obj
            (((a j).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (t ≫ πj i j))))) := by
      intro t
      let ei₁ : ((a i).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (t ≫ πi i j))) ≅
          ((O i).toSchPseudofunctor.map t.op.toLoc).toFunctor.obj zi := by
        rw [hzi]
        exact (Cat.Hom.toNatIso ((a i).naturality t.op.toLoc)).app
          (ULift.up (Discrete.mk (πi i j)))
      let ej₁ : ((a j).app ⟨op T⟩).toFunctor.obj (ULift.up (Discrete.mk (t ≫ πj i j))) ≅
          ((O j).toSchPseudofunctor.map t.op.toLoc).toFunctor.obj zj := by
        rw [hzj]
        exact (Cat.Hom.toNatIso ((a j).naturality t.op.toLoc)).app
          (ULift.up (Discrete.mk (πj i j)))
      let eoi := (Cat.Hom.toNatIso ((o i).naturality t.op.toLoc)).app zi
      let eoj := (Cat.Hom.toNatIso ((o j).naturality t.op.toLoc)).app zj
      exact ⟨((o i).app ⟨op T⟩).toFunctor.mapIso ei₁ ≪≫ eoi ≪≫
        ((twoFibreProductStack f' f'').toSchPseudofunctor.map t.op.toLoc).toFunctor.mapIso eij ≪≫
        eoj.symm ≪≫ ((o j).app ⟨op T⟩).toFunctor.mapIso ej₁.symm⟩
    obtain ⟨ep1⟩ := hpull t₁
    obtain ⟨ep2⟩ := hpull t₂
    constructor
    · rintro ⟨ea⟩
      apply hmon_o j T
      exact ⟨ep1.symm ≪≫ ((o i).app ⟨op T⟩).toFunctor.mapIso ea ≪≫ ep2⟩
    · rintro ⟨ea⟩
      apply hmon_o i T
      exact ⟨ep1 ≪≫ ((o j).app ⟨op T⟩).toFunctor.mapIso ea ≪≫ ep2.symm⟩
  -- Step 6: `q` and `qj` have the exact same fibres on points.
  have hfib : ∀ p₁ p₂ : P i j, q.base p₁ = q.base p₂ ↔ qj.base p₁ = qj.base p₂ := by
    have hvrep : ∀ k, IsRepresentableWith
        (fun Y T q => ∃ (Z : Scheme.{u}) (e : yoneda.obj Z ≅ Y) (p : Z ⟶ T),
          e.hom ≫ q = yoneda.map p ∧
          IsFinite p ∧ Flat p ∧ LocallyOfFinitePresentation p ∧ Surjective p) (a k) :=
      fun k => ⟨(schemeStack (A k)).isGroupoid, (O k).isGroupoid, fun T t => by
        obtain ⟨R, Z, e, p, h⟩ := hfin k T t
        exact ⟨R, Z, e, p, h⟩⟩
    intro p₁ p₂
    constructor
    · intro hp
      have hqqp : (πi i j ≫ qq i).base p₁ = (πi i j ≫ qq i).base p₂ := by
        rw [← hfac1]
        exact congrArg f.base hp
      obtain ⟨t0, ht1, ht2⟩ := Scheme.Pullback.exists_preimage_pullback p₁ p₂ hqqp
      let K0 := AlgebraicClosure ↥((pullback (πi i j ≫ qq i) (πi i j ≫ qq i)).residueField t0)
      let γ0 : Spec (.of K0) ⟶ pullback (πi i j ≫ qq i) (πi i j ≫ qq i) :=
        Spec.map (CommRingCat.ofHom
          (algebraMap ↥((pullback (πi i j ≫ qq i) (πi i j ≫ qq i)).residueField t0) K0)) ≫
        (pullback (πi i j ≫ qq i) (πi i j ≫ qq i)).fromSpecResidueField t0
      have hγ0base : γ0.base ⟨⊥, inferInstance⟩ = t0 := by
        have hmap : (Spec.map (CommRingCat.ofHom
            (algebraMap ↥((pullback (πi i j ≫ qq i) (πi i j ≫ qq i)).residueField t0) K0))).base
            ⟨⊥, inferInstance⟩ = ⟨⊥, inferInstance⟩ := Subsingleton.elim _ _
        calc γ0.base ⟨⊥, inferInstance⟩
            = ((pullback (πi i j ≫ qq i) (πi i j ≫ qq i)).fromSpecResidueField t0).base
                ((Spec.map (CommRingCat.ofHom
                  (algebraMap ↥((pullback (πi i j ≫ qq i) (πi i j ≫ qq i)).residueField t0)
                    K0))).base ⟨⊥, inferInstance⟩) := rfl
          _ = ((pullback (πi i j ≫ qq i) (πi i j ≫ qq i)).fromSpecResidueField t0).base
                ⟨⊥, inferInstance⟩ := by rw [hmap]
          _ = t0 := Scheme.fromSpecResidueField_apply t0 _
      let α : Spec (.of K0) ⟶ P i j := γ0 ≫ pullback.fst (πi i j ≫ qq i) (πi i j ≫ qq i)
      let β : Spec (.of K0) ⟶ P i j := γ0 ≫ pullback.snd (πi i j ≫ qq i) (πi i j ≫ qq i)
      have hαβ : (α ≫ πi i j) ≫ qq i = (β ≫ πi i j) ≫ qq i := by
        simp only [α, β, Category.assoc]
        exact congrArg (γ0 ≫ ·) (pullback.condition (f := πi i j ≫ qq i) (g := πi i j ≫ qq i))
      have heiso_i := wellNighAffine_coarse_geometric_injective (O i) (hW i) (A i) (hA i)
        (a i) (hvrep i) (U i) haff_i (w i) (hwinit i) K0
        (((a i).app ⟨op (Spec (.of K0))⟩).toFunctor.obj (ULift.up (Discrete.mk (α ≫ πi i j))))
        (((a i).app ⟨op (Spec (.of K0))⟩).toFunctor.obj (ULift.up (Discrete.mk (β ≫ πi i j))))
        (by rw [hptq i _ (α ≫ πi i j), hptq i _ (β ≫ πi i j)]; exact hαβ)
      obtain ⟨eiso_j⟩ := (heq_a (Spec (.of K0)) α β).mp heiso_i
      have hαβ_j : (α ≫ πj i j) ≫ qq j = (β ≫ πj i j) ≫ qq j := by
        have h := hom_eq (yoneda.obj (U j)) (((w j).app ⟨op (Spec (.of K0))⟩).toFunctor.map eiso_j.hom)
        rw [← hptq j _ (α ≫ πj i j), ← hptq j _ (β ≫ πj i j)]
        exact h
      have h1 := congrArg (fun m : Spec (.of K0) ⟶ U j => m.base ⟨⊥, inferInstance⟩) hαβ_j
      have hαbase : α.base ⟨⊥, inferInstance⟩ = p₁ := by
        change (pullback.fst (πi i j ≫ qq i) (πi i j ≫ qq i)).base
          (γ0.base ⟨⊥, inferInstance⟩) = p₁
        rw [hγ0base]; exact ht1
      have hβbase : β.base ⟨⊥, inferInstance⟩ = p₂ := by
        change (pullback.snd (πi i j ≫ qq i) (πi i j ≫ qq i)).base
          (γ0.base ⟨⊥, inferInstance⟩) = p₂
        rw [hγ0base]; exact ht2
      have hqqj : (πj i j ≫ qq j).base p₁ = (πj i j ≫ qq j).base p₂ := by
        change (qq j).base ((πj i j).base (α.base ⟨⊥, inferInstance⟩)) =
          (qq j).base ((πj i j).base (β.base ⟨⊥, inferInstance⟩)) at h1
        rw [hαbase, hβbase] at h1
        exact h1
      apply fj.isOpenEmbedding.injective
      have hfa : fj.base (qj.base p₁) = (πj i j ≫ qq j).base p₁ :=
        congrArg (fun m : P i j ⟶ U j => m.base p₁) hfac2
      have hfb : fj.base (qj.base p₂) = (πj i j ≫ qq j).base p₂ :=
        congrArg (fun m : P i j ⟶ U j => m.base p₂) hfac2
      rw [hfa, hfb, hqqj]
    · intro hp
      have hqqp : (πj i j ≫ qq j).base p₁ = (πj i j ≫ qq j).base p₂ := by
        rw [← hfac2]
        exact congrArg fj.base hp
      obtain ⟨t0, ht1, ht2⟩ := Scheme.Pullback.exists_preimage_pullback p₁ p₂ hqqp
      let K0 := AlgebraicClosure ↥((pullback (πj i j ≫ qq j) (πj i j ≫ qq j)).residueField t0)
      let γ0 : Spec (.of K0) ⟶ pullback (πj i j ≫ qq j) (πj i j ≫ qq j) :=
        Spec.map (CommRingCat.ofHom
          (algebraMap ↥((pullback (πj i j ≫ qq j) (πj i j ≫ qq j)).residueField t0) K0)) ≫
        (pullback (πj i j ≫ qq j) (πj i j ≫ qq j)).fromSpecResidueField t0
      have hγ0base : γ0.base ⟨⊥, inferInstance⟩ = t0 := by
        have hmap : (Spec.map (CommRingCat.ofHom
            (algebraMap ↥((pullback (πj i j ≫ qq j) (πj i j ≫ qq j)).residueField t0) K0))).base
            ⟨⊥, inferInstance⟩ = ⟨⊥, inferInstance⟩ := Subsingleton.elim _ _
        calc γ0.base ⟨⊥, inferInstance⟩
            = ((pullback (πj i j ≫ qq j) (πj i j ≫ qq j)).fromSpecResidueField t0).base
                ((Spec.map (CommRingCat.ofHom
                  (algebraMap ↥((pullback (πj i j ≫ qq j) (πj i j ≫ qq j)).residueField t0)
                    K0))).base ⟨⊥, inferInstance⟩) := rfl
          _ = ((pullback (πj i j ≫ qq j) (πj i j ≫ qq j)).fromSpecResidueField t0).base
                ⟨⊥, inferInstance⟩ := by rw [hmap]
          _ = t0 := Scheme.fromSpecResidueField_apply t0 _
      let α : Spec (.of K0) ⟶ P i j := γ0 ≫ pullback.fst (πj i j ≫ qq j) (πj i j ≫ qq j)
      let β : Spec (.of K0) ⟶ P i j := γ0 ≫ pullback.snd (πj i j ≫ qq j) (πj i j ≫ qq j)
      have hαβ : (α ≫ πj i j) ≫ qq j = (β ≫ πj i j) ≫ qq j := by
        simp only [α, β, Category.assoc]
        exact congrArg (γ0 ≫ ·) (pullback.condition (f := πj i j ≫ qq j) (g := πj i j ≫ qq j))
      have heiso_j := wellNighAffine_coarse_geometric_injective (O j) (hW j) (A j) (hA j)
        (a j) (hvrep j) (U j) haff_j (w j) (hwinit j) K0
        (((a j).app ⟨op (Spec (.of K0))⟩).toFunctor.obj (ULift.up (Discrete.mk (α ≫ πj i j))))
        (((a j).app ⟨op (Spec (.of K0))⟩).toFunctor.obj (ULift.up (Discrete.mk (β ≫ πj i j))))
        (by rw [hptq j _ (α ≫ πj i j), hptq j _ (β ≫ πj i j)]; exact hαβ)
      obtain ⟨eiso_i⟩ := (heq_a (Spec (.of K0)) α β).mpr heiso_j
      have hαβ_i : (α ≫ πi i j) ≫ qq i = (β ≫ πi i j) ≫ qq i := by
        have h := hom_eq (yoneda.obj (U i)) (((w i).app ⟨op (Spec (.of K0))⟩).toFunctor.map eiso_i.hom)
        rw [← hptq i _ (α ≫ πi i j), ← hptq i _ (β ≫ πi i j)]
        exact h
      have h1 := congrArg (fun m : Spec (.of K0) ⟶ U i => m.base ⟨⊥, inferInstance⟩) hαβ_i
      have hαbase : α.base ⟨⊥, inferInstance⟩ = p₁ := by
        change (pullback.fst (πj i j ≫ qq j) (πj i j ≫ qq j)).base
          (γ0.base ⟨⊥, inferInstance⟩) = p₁
        rw [hγ0base]; exact ht1
      have hβbase : β.base ⟨⊥, inferInstance⟩ = p₂ := by
        change (pullback.snd (πj i j ≫ qq j) (πj i j ≫ qq j)).base
          (γ0.base ⟨⊥, inferInstance⟩) = p₂
        rw [hγ0base]; exact ht2
      have hqqi : (πi i j ≫ qq i).base p₁ = (πi i j ≫ qq i).base p₂ := by
        change (qq i).base ((πi i j).base (α.base ⟨⊥, inferInstance⟩)) =
          (qq i).base ((πi i j).base (β.base ⟨⊥, inferInstance⟩)) at h1
        rw [hαbase, hβbase] at h1
        exact h1
      apply f.isOpenEmbedding.injective
      have hfa : f.base (q.base p₁) = (πi i j ≫ qq i).base p₁ :=
        congrArg (fun m : P i j ⟶ U i => m.base p₁) hfac1
      have hfb : f.base (q.base p₂) = (πi i j ≫ qq i).base p₂ :=
        congrArg (fun m : P i j ⟶ U i => m.base p₂) hfac1
      rw [hfa, hfb, hqqi]
  -- Step 7: Build the homeomorphism `h : V.carrier ≃ₜ Vj.carrier` with `h ∘ q = qj`.
  let hfun : V.carrier → Vj.carrier := fun v => qj.base (Classical.choose (hqsurj.surj v))
  let hinv : Vj.carrier → V.carrier := fun v' => q.base (Classical.choose (hqjsurj.surj v'))
  have hfun_q : ∀ p : P i j, hfun (q.base p) = qj.base p := by
    intro p
    exact (hfib _ _).mp (Classical.choose_spec (hqsurj.surj (q.base p)))
  have hinv_q' : ∀ p : P i j, hinv (qj.base p) = q.base p := by
    intro p
    exact (hfib _ _).mpr (Classical.choose_spec (hqjsurj.surj (qj.base p)))
  let htop : V.carrier ≃ₜ Vj.carrier :=
    { toFun := hfun
      invFun := hinv
      left_inv := fun v => by
        obtain ⟨p, rfl⟩ := hqsurj.surj v
        rw [hfun_q, hinv_q']
      right_inv := fun v' => by
        obtain ⟨p, rfl⟩ := hqjsurj.surj v'
        rw [hinv_q', hfun_q]
      continuous_toFun := hquot_q.continuous_iff.mpr (by
        have : hfun ∘ q.base = qj.base := funext hfun_q
        rw [this]; exact qj.continuous)
      continuous_invFun := hquot_qj.continuous_iff.mpr (by
        have : hinv ∘ qj.base = q.base := funext hinv_q'
        rw [this]; exact q.continuous) }
  -- Step 8: Injectivity of `q.app` and `qj.app` from stalk injectivity.
  have hqapp_inj : ∀ W : V.Opens, Function.Injective (q.app W) := by
    intro W s₁ s₂ hs
    have hF : V.presheaf.IsSheaf := V.IsSheaf
    refine TopCat.Presheaf.IsSheaf.section_ext hF fun v hv => ?_
    obtain ⟨p, hpv⟩ := hqsurj.surj v
    have hgerm : V.presheaf.germ W v hv s₁ = V.presheaf.germ W v hv s₂ := by
      have hpW : p ∈ q ⁻¹ᵁ W := by change q.base p ∈ W; rwa [hpv]
      have h1 : q.stalkMap p (V.presheaf.germ W (q.base p) hpW s₁) =
          q.stalkMap p (V.presheaf.germ W (q.base p) hpW s₂) := by
        calc q.stalkMap p (V.presheaf.germ W (q.base p) hpW s₁)
            = (P i j).presheaf.germ (q ⁻¹ᵁ W) p hpW (q.app W s₁) :=
              Scheme.Hom.germ_stalkMap_apply (f := q) (U := W) (x := p) (hx := hpW) (y := s₁)
          _ = (P i j).presheaf.germ (q ⁻¹ᵁ W) p hpW (q.app W s₂) := by rw [hs]
          _ = q.stalkMap p (V.presheaf.germ W (q.base p) hpW s₂) :=
              (Scheme.Hom.germ_stalkMap_apply (f := q) (U := W) (x := p) (hx := hpW) (y := s₂)).symm
      have h2 := hqstalk p h1
      have hcongr : ∀ {x y : V} (he : x = y) (hx : x ∈ W) (hy : y ∈ W),
          V.presheaf.germ W x hx s₁ = V.presheaf.germ W x hx s₂ →
          V.presheaf.germ W y hy s₁ = V.presheaf.germ W y hy s₂ := by
        rintro x _ rfl hx _ h; exact h
      exact hcongr hpv hpW hv h2
    obtain ⟨U₀, hvU₀, hU₀le, hU₀le', heq⟩ := V.presheaf.germ_eq v hv hv s₁ s₂ hgerm
    refine ⟨U₀, hU₀le.le, hvU₀, ?_⟩
    rw [show homOfLE hU₀le.le = hU₀le from Subsingleton.elim _ _]
    rw [show hU₀le' = hU₀le from Subsingleton.elim _ _] at heq
    exact heq
  have hqjapp_inj : ∀ W' : Vj.Opens, Function.Injective (qj.app W') := by
    intro W' s₁ s₂ hs
    have hF : Vj.presheaf.IsSheaf := Vj.IsSheaf
    refine TopCat.Presheaf.IsSheaf.section_ext hF fun v hv => ?_
    obtain ⟨p, hpv⟩ := hqjsurj.surj v
    have hgerm : Vj.presheaf.germ W' v hv s₁ = Vj.presheaf.germ W' v hv s₂ := by
      have hpW : p ∈ qj ⁻¹ᵁ W' := by change qj.base p ∈ W'; rwa [hpv]
      have h1 : qj.stalkMap p (Vj.presheaf.germ W' (qj.base p) hpW s₁) =
          qj.stalkMap p (Vj.presheaf.germ W' (qj.base p) hpW s₂) := by
        calc qj.stalkMap p (Vj.presheaf.germ W' (qj.base p) hpW s₁)
            = (P i j).presheaf.germ (qj ⁻¹ᵁ W') p hpW (qj.app W' s₁) :=
              Scheme.Hom.germ_stalkMap_apply (f := qj) (U := W') (x := p) (hx := hpW) (y := s₁)
          _ = (P i j).presheaf.germ (qj ⁻¹ᵁ W') p hpW (qj.app W' s₂) := by rw [hs]
          _ = qj.stalkMap p (Vj.presheaf.germ W' (qj.base p) hpW s₂) :=
              (Scheme.Hom.germ_stalkMap_apply (f := qj) (U := W') (x := p) (hx := hpW) (y := s₂)).symm
      have h2 := hqjstalk p h1
      have hcongr : ∀ {x y : Vj} (he : x = y) (hx : x ∈ W') (hy : y ∈ W'),
          Vj.presheaf.germ W' x hx s₁ = Vj.presheaf.germ W' x hx s₂ →
          Vj.presheaf.germ W' y hy s₁ = Vj.presheaf.germ W' y hy s₂ := by
        rintro x _ rfl hx _ h; exact h
      exact hcongr hpv hpW hv h2
    obtain ⟨U₀, hvU₀, hU₀le, hU₀le', heq⟩ := Vj.presheaf.germ_eq v hv hv s₁ s₂ hgerm
    refine ⟨U₀, hU₀le.le, hvU₀, ?_⟩
    rw [show homOfLE hU₀le.le = hU₀le from Subsingleton.elim _ _]
    rw [show hU₀le' = hU₀le from Subsingleton.elim _ _] at heq
    exact heq
  -- Step 9: Structure sheaf image inclusion (using `heq_a` and localization of `eqLocus`).
  have hpre_eq : ∀ W' : Vj.Opens,
      qj ⁻¹ᵁ W' = q ⁻¹ᵁ ((TopologicalSpace.Opens.map (TopCat.ofHom htop.toContinuousMap)).obj W') := by
    intro W'
    ext p
    show qj.base p ∈ W' ↔ htop (q.base p) ∈ W'
    rw [show htop (q.base p) = qj.base p from hfun_q p]
  have hpre_eq_symm : ∀ W : V.Opens,
      q ⁻¹ᵁ W = qj ⁻¹ᵁ ((TopologicalSpace.Opens.map (TopCat.ofHom htop.symm.toContinuousMap)).obj W) := by
    intro W
    ext p
    show q.base p ∈ W ↔ htop.symm (qj.base p) ∈ W
    rw [show htop.symm (qj.base p) = q.base p from hinv_q' p]
  -- Groupoid invariance of `qq i` and `qq j`.
  have hsq_i : Gi.source ≫ qq i = Gi.target ≫ qq i := by
    haveI : IsIso di.hom := inferInstance
    rw [← cancel_mono di.hom, Category.assoc, Category.assoc, hqq_di,
      ← Category.assoc, ← Category.assoc]
    have hq0π : (A i).isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
        (Subring.subtype (Gi.source.appTop.hom.eqLocus Gi.target.appTop.hom))) =
        Gi.source.affineCoequalizerπ Gi.target := by
      rw [Scheme.Hom.affineCoequalizerπ_def]
      simp only [Scheme.isoSpec_hom, Subring.subtype]
    have := Scheme.Hom.affineCoequalizer_condition Gi.source Gi.target
    rw [← hq0π] at this
    simpa only [Category.assoc] using this
  have hsq_j : Gj.source ≫ qq j = Gj.target ≫ qq j := by
    haveI : IsIso dj.hom := inferInstance
    rw [← cancel_mono dj.hom, Category.assoc, Category.assoc, hqq_dj,
      ← Category.assoc, ← Category.assoc]
    have hq0π : (A j).isoSpec.hom ≫ Spec.map (CommRingCat.ofHom
        (Subring.subtype (Gj.source.appTop.hom.eqLocus Gj.target.appTop.hom))) =
        Gj.source.affineCoequalizerπ Gj.target := by
      rw [Scheme.Hom.affineCoequalizerπ_def]
      simp only [Scheme.isoSpec_hom, Subring.subtype]
    have := Scheme.Hom.affineCoequalizer_condition Gj.source Gj.target
    rw [← hq0π] at this
    simpa only [Category.assoc] using this
  -- Groupoid-relation pullbacks along `πi` agree after composing with `qj`.
  have hrel_qj : ∀ (T : Scheme.{u}) (r : T ⟶ Ri)
      (r₁ r₂ : T ⟶ P i j),
      r₁ ≫ πi i j = r ≫ Gi.source →
      r₂ ≫ πi i j = r ≫ Gi.target →
      r₁ ≫ qj = r₂ ≫ qj := by
    intro T r r₁ r₂ hr₁ hr₂
    have htoS : Rrep_i.toSource.app (op T) (ε_i.hom.app (op T) r) = r ≫ Gi.source := by
      have := congrArg (fun m => m.app (op T) r) hs_id_i
      simpa using this
    have htoB : Rrep_i.toBase.app (op T) (ε_i.hom.app (op T) r) = r ≫ Gi.target := by
      have := congrArg (fun m => m.app (op T) r) ht_id_i
      simpa using this
    let c := Rrep_i.objOf (ε_i.hom.app (op T) r)
    have hfst : c.fst = ULift.up (Discrete.mk (r₁ ≫ πi i j)) := by
      have h1 : Pseudofunctor.ofPresheaf.objEquiv (op T) c.fst = r ≫ Gi.source := by
        have h := Rrep_i.toSource_app (op T) (ε_i.hom.app (op T) r)
        exact h.symm.trans htoS
      apply ULift.ext; apply Discrete.ext
      exact h1.trans hr₁.symm
    have hsnd : c.snd = ULift.up (Discrete.mk (r₂ ≫ πi i j)) := by
      have h1 : Pseudofunctor.ofPresheaf.objEquiv (op T) c.snd = r ≫ Gi.target := by
        have h := Rrep_i.toBase_app (op T) (ε_i.hom.app (op T) r)
        exact h.symm.trans htoB
      apply ULift.ext; apply Discrete.ext
      exact h1.trans hr₂.symm
    have heiso_i : Nonempty (((a i).app ⟨op T⟩).toFunctor.obj
          (ULift.up (Discrete.mk (r₁ ≫ πi i j))) ≅
        ((a i).app ⟨op T⟩).toFunctor.obj
          (ULift.up (Discrete.mk (r₂ ≫ πi i j)))) :=
      ⟨(eqToIso (congrArg ((a i).app ⟨op T⟩).toFunctor.obj hfst.symm)) ≪≫
        c.iso ≪≫
        (eqToIso (congrArg ((a i).app ⟨op T⟩).toFunctor.obj hsnd))⟩
    obtain ⟨eiso_j⟩ := (heq_a T r₁ r₂).mp heiso_i
    have hqqj : (r₁ ≫ πj i j) ≫ qq j = (r₂ ≫ πj i j) ≫ qq j := by
      have h := hom_eq (yoneda.obj (U j)) (((w j).app ⟨op T⟩).toFunctor.map eiso_j.hom)
      rw [← hptq j T (r₁ ≫ πj i j), ← hptq j T (r₂ ≫ πj i j)]
      exact h
    haveI : Mono fj := IsOpenImmersion.le_monomorphisms fj ‹_›
    rw [← cancel_mono fj, Category.assoc, Category.assoc, hfac2,
      ← Category.assoc, ← Category.assoc]
    exact hqqj
  -- Symmetric groupoid-relation pullbacks along `πj` agree after composing with `q`.
  have hrel_q : ∀ (T : Scheme.{u}) (r : T ⟶ Rj)
      (r₁ r₂ : T ⟶ P i j),
      r₁ ≫ πj i j = r ≫ Gj.source →
      r₂ ≫ πj i j = r ≫ Gj.target →
      r₁ ≫ q = r₂ ≫ q := by
    intro T r r₁ r₂ hr₁ hr₂
    have htoS : Rrep_j.toSource.app (op T) (ε_j.hom.app (op T) r) = r ≫ Gj.source := by
      have := congrArg (fun m => m.app (op T) r) hs_id_j
      simpa using this
    have htoB : Rrep_j.toBase.app (op T) (ε_j.hom.app (op T) r) = r ≫ Gj.target := by
      have := congrArg (fun m => m.app (op T) r) ht_id_j
      simpa using this
    let c := Rrep_j.objOf (ε_j.hom.app (op T) r)
    have hfst : c.fst = ULift.up (Discrete.mk (r₁ ≫ πj i j)) := by
      have h1 : Pseudofunctor.ofPresheaf.objEquiv (op T) c.fst = r ≫ Gj.source := by
        have h := Rrep_j.toSource_app (op T) (ε_j.hom.app (op T) r)
        exact h.symm.trans htoS
      apply ULift.ext; apply Discrete.ext
      exact h1.trans hr₁.symm
    have hsnd : c.snd = ULift.up (Discrete.mk (r₂ ≫ πj i j)) := by
      have h1 : Pseudofunctor.ofPresheaf.objEquiv (op T) c.snd = r ≫ Gj.target := by
        have h := Rrep_j.toBase_app (op T) (ε_j.hom.app (op T) r)
        exact h.symm.trans htoB
      apply ULift.ext; apply Discrete.ext
      exact h1.trans hr₂.symm
    have heiso_j : Nonempty (((a j).app ⟨op T⟩).toFunctor.obj
          (ULift.up (Discrete.mk (r₁ ≫ πj i j))) ≅
        ((a j).app ⟨op T⟩).toFunctor.obj
          (ULift.up (Discrete.mk (r₂ ≫ πj i j)))) :=
      ⟨(eqToIso (congrArg ((a j).app ⟨op T⟩).toFunctor.obj hfst.symm)) ≪≫
        c.iso ≪≫
        (eqToIso (congrArg ((a j).app ⟨op T⟩).toFunctor.obj hsnd))⟩
    obtain ⟨eiso_i⟩ := (heq_a T r₁ r₂).mpr heiso_j
    have hqqi : (r₁ ≫ πi i j) ≫ qq i = (r₂ ≫ πi i j) ≫ qq i := by
      have h := hom_eq (yoneda.obj (U i)) (((w i).app ⟨op T⟩).toFunctor.map eiso_i.hom)
      rw [← hptq i T (r₁ ≫ πi i j), ← hptq i T (r₂ ≫ πi i j)]
      exact h
    haveI : Mono f := IsOpenImmersion.le_monomorphisms f hf
    rw [← cancel_mono f, Category.assoc, Category.assoc, hfac1,
      ← Category.assoc, ← Category.assoc]
    exact hqqi
  have hsub_ji : ∀ (W' : Vj.Opens) (s : Γ(Vj, W')),
      ∃ t : Γ(V, (TopologicalSpace.Opens.map (TopCat.ofHom htop.toContinuousMap)).obj W'),
        q.app ((TopologicalSpace.Opens.map (TopCat.ofHom htop.toContinuousMap)).obj W') t =
          (P i j).presheaf.map (eqToHom (hpre_eq W').symm).op (qj.app W' s) :=
    fun W' s => subPullbackAux (hA i) hRi_aff Gi (qq i) di hqq_di hsq_i (πi i j) f q hqsurj qj
      hfac1 htop hsat_i hrel_qj hqapp_inj hpre_eq W' s
  have hsub_ij : ∀ (W : V.Opens) (t : Γ(V, W)),
      ∃ s : Γ(Vj, (TopologicalSpace.Opens.map (TopCat.ofHom htop.symm.toContinuousMap)).obj W),
        qj.app ((TopologicalSpace.Opens.map (TopCat.ofHom htop.symm.toContinuousMap)).obj W) s =
          (P i j).presheaf.map (eqToHom (hpre_eq_symm W).symm).op (q.app W t) :=
    fun W t => subPullbackAux (hA j) hRj_aff Gj (qq j) dj hqq_dj hsq_j (πj i j) fj qj hqjsurj q
      hfac2 htop.symm hsat_j hrel_q hqjapp_inj hpre_eq_symm W t
  -- Step 10: Assemble the scheme isomorphism `φ : V ≅ Vj` with `q ≫ φ.hom = qj`.
  let hbase : V.toTopCat ⟶ Vj.toTopCat := TopCat.ofHom htop.toContinuousMap
  let hbase_inv : Vj.toTopCat ⟶ V.toTopCat := TopCat.ofHom htop.symm.toContinuousMap
  let hsub_ji' : ∀ (W' : Vj.Opens) (s : Γ(Vj, W')),
      ∃ t : Γ(V, (TopologicalSpace.Opens.map hbase).obj W'),
        q.app ((TopologicalSpace.Opens.map hbase).obj W') t =
          (P i j).presheaf.map (eqToHom (hpre_eq W').symm).op (qj.app W' s) :=
    hsub_ji
  let hsub_ij' : ∀ (W : V.Opens) (t : Γ(V, W)),
      ∃ s : Γ(Vj, (TopologicalSpace.Opens.map hbase_inv).obj W),
        qj.app ((TopologicalSpace.Opens.map hbase_inv).obj W) s =
          (P i j).presheaf.map (eqToHom (hpre_eq_symm W).symm).op (q.app W t) :=
    hsub_ij
  let cApp : ∀ W' : Vj.Opens,
      Γ(Vj, W') →+* Γ(V, (TopologicalSpace.Opens.map hbase).obj W') := fun W' =>
    { toFun := fun s => Classical.choose (hsub_ji' W' s)
      map_one' := hqapp_inj _ (by
        have h1 := Classical.choose_spec (hsub_ji' W' 1)
        exact h1.trans (by
          rw [map_one, map_one]
          exact (map_one (q.app ((TopologicalSpace.Opens.map hbase).obj W')).hom).symm))
      map_mul' := fun s₁ s₂ => hqapp_inj _ (by
        have h12 := Classical.choose_spec (hsub_ji' W' (s₁ * s₂))
        have h1 := Classical.choose_spec (hsub_ji' W' s₁)
        have h2 := Classical.choose_spec (hsub_ji' W' s₂)
        rw [h12, map_mul, map_mul, map_mul (q.app ((TopologicalSpace.Opens.map hbase).obj W')).hom]
        exact congrArg₂ (· * ·) h1.symm h2.symm)
      map_zero' := hqapp_inj _ (by
        have h0 := Classical.choose_spec (hsub_ji' W' 0)
        exact h0.trans (by
          rw [map_zero, map_zero]
          exact (map_zero (q.app ((TopologicalSpace.Opens.map hbase).obj W')).hom).symm))
      map_add' := fun s₁ s₂ => hqapp_inj _ (by
        have h12 := Classical.choose_spec (hsub_ji' W' (s₁ + s₂))
        have h1 := Classical.choose_spec (hsub_ji' W' s₁)
        have h2 := Classical.choose_spec (hsub_ji' W' s₂)
        rw [h12, map_add, map_add, map_add (q.app ((TopologicalSpace.Opens.map hbase).obj W')).hom]
        exact congrArg₂ (· + ·) h1.symm h2.symm) }
  let c : Vj.presheaf ⟶ (TopCat.Presheaf.pushforward CommRingCat hbase).obj V.presheaf :=
    { app := fun W' => CommRingCat.ofHom (cApp W'.unop)
      naturality := fun {U₁ U₂} h => by
        ext s
        apply hqapp_inj
        have hnat1 : q.app ((TopologicalSpace.Opens.map hbase).obj U₂.unop)
            (V.presheaf.map ((TopologicalSpace.Opens.map hbase).map h.unop).op
              (Classical.choose (hsub_ji' U₁.unop s))) =
          (P i j).presheaf.map ((TopologicalSpace.Opens.map q.base).map
              ((TopologicalSpace.Opens.map hbase).map h.unop)).op
            (q.app ((TopologicalSpace.Opens.map hbase).obj U₁.unop)
              (Classical.choose (hsub_ji' U₁.unop s))) :=
          congrArg (fun m => m (Classical.choose (hsub_ji' U₁.unop s)))
            (q.c.naturality ((TopologicalSpace.Opens.map hbase).map h.unop).op)
        have hnat2 : qj.app U₂.unop (Vj.presheaf.map h s) =
          (P i j).presheaf.map ((TopologicalSpace.Opens.map qj.base).map h.unop).op
            (qj.app U₁.unop s) :=
          congrArg (fun m => m s) (qj.c.naturality h)
        change (q.app ((TopologicalSpace.Opens.map hbase).obj U₂.unop))
            (Classical.choose (hsub_ji' U₂.unop (Vj.presheaf.map h s))) =
          (q.app ((TopologicalSpace.Opens.map hbase).obj U₂.unop))
            (V.presheaf.map ((TopologicalSpace.Opens.map hbase).map h.unop).op
              (Classical.choose (hsub_ji' U₁.unop s)))
        rw [Classical.choose_spec (hsub_ji' U₂.unop _), hnat1,
          Classical.choose_spec (hsub_ji' U₁.unop s), hnat2]
        have hL : (P i j).presheaf.map (eqToHom (hpre_eq U₂.unop).symm).op
              ((P i j).presheaf.map ((TopologicalSpace.Opens.map qj.base).map h.unop).op
                (qj.app U₁.unop s)) =
            (qj.app U₁.unop ≫ (P i j).presheaf.map
              (((TopologicalSpace.Opens.map qj.base).map h.unop).op ≫
                (eqToHom (hpre_eq U₂.unop).symm).op)) s := by
          simp only [CommRingCat.comp_apply, Functor.map_comp]
        have hR : (P i j).presheaf.map ((TopologicalSpace.Opens.map q.base).map
                ((TopologicalSpace.Opens.map hbase).map h.unop)).op
              ((P i j).presheaf.map (eqToHom (hpre_eq U₁.unop).symm).op
                (qj.app U₁.unop s)) =
            (qj.app U₁.unop ≫ (P i j).presheaf.map
              ((eqToHom (hpre_eq U₁.unop).symm).op ≫
                ((TopologicalSpace.Opens.map q.base).map
                  ((TopologicalSpace.Opens.map hbase).map h.unop)).op)) s := by
          rw [show (P i j).presheaf.map
                ((eqToHom (hpre_eq U₁.unop).symm).op ≫
                  ((TopologicalSpace.Opens.map q.base).map
                    ((TopologicalSpace.Opens.map hbase).map h.unop)).op) =
              (P i j).presheaf.map (eqToHom (hpre_eq U₁.unop).symm).op ≫
                (P i j).presheaf.map ((TopologicalSpace.Opens.map q.base).map
                  ((TopologicalSpace.Opens.map hbase).map h.unop)).op from
            (P i j).presheaf.map_comp _ _]
          rfl
        rw [hL, hR]
        exact congrArg (fun k => (qj.app U₁.unop ≫ (P i j).presheaf.map k) s)
          (Subsingleton.elim _ _) }
  let cApp_inv : ∀ W : V.Opens,
      Γ(V, W) →+* Γ(Vj, (TopologicalSpace.Opens.map hbase_inv).obj W) := fun W =>
    { toFun := fun t => Classical.choose (hsub_ij' W t)
      map_one' := hqjapp_inj _ (by
        have h1 := Classical.choose_spec (hsub_ij' W 1)
        exact h1.trans (by
          rw [map_one, map_one]
          exact (map_one (qj.app ((TopologicalSpace.Opens.map hbase_inv).obj W)).hom).symm))
      map_mul' := fun t₁ t₂ => hqjapp_inj _ (by
        have h12 := Classical.choose_spec (hsub_ij' W (t₁ * t₂))
        have h1 := Classical.choose_spec (hsub_ij' W t₁)
        have h2 := Classical.choose_spec (hsub_ij' W t₂)
        rw [h12, map_mul, map_mul, map_mul (qj.app ((TopologicalSpace.Opens.map hbase_inv).obj W)).hom]
        exact congrArg₂ (· * ·) h1.symm h2.symm)
      map_zero' := hqjapp_inj _ (by
        have h0 := Classical.choose_spec (hsub_ij' W 0)
        exact h0.trans (by
          rw [map_zero, map_zero]
          exact (map_zero (qj.app ((TopologicalSpace.Opens.map hbase_inv).obj W)).hom).symm))
      map_add' := fun t₁ t₂ => hqjapp_inj _ (by
        have h12 := Classical.choose_spec (hsub_ij' W (t₁ + t₂))
        have h1 := Classical.choose_spec (hsub_ij' W t₁)
        have h2 := Classical.choose_spec (hsub_ij' W t₂)
        rw [h12, map_add, map_add, map_add (qj.app ((TopologicalSpace.Opens.map hbase_inv).obj W)).hom]
        exact congrArg₂ (· + ·) h1.symm h2.symm) }
  let c_inv : V.presheaf ⟶ (TopCat.Presheaf.pushforward CommRingCat hbase_inv).obj Vj.presheaf :=
    { app := fun W => CommRingCat.ofHom (cApp_inv W.unop)
      naturality := fun {U₁ U₂} h => by
        ext t
        apply hqjapp_inj
        have hnat1 : qj.app ((TopologicalSpace.Opens.map hbase_inv).obj U₂.unop)
            (Vj.presheaf.map ((TopologicalSpace.Opens.map hbase_inv).map h.unop).op
              (Classical.choose (hsub_ij' U₁.unop t))) =
          (P i j).presheaf.map ((TopologicalSpace.Opens.map qj.base).map
              ((TopologicalSpace.Opens.map hbase_inv).map h.unop)).op
            (qj.app ((TopologicalSpace.Opens.map hbase_inv).obj U₁.unop)
              (Classical.choose (hsub_ij' U₁.unop t))) :=
          congrArg (fun m => m (Classical.choose (hsub_ij' U₁.unop t)))
            (qj.c.naturality ((TopologicalSpace.Opens.map hbase_inv).map h.unop).op)
        have hnat2 : q.app U₂.unop (V.presheaf.map h t) =
          (P i j).presheaf.map ((TopologicalSpace.Opens.map q.base).map h.unop).op
            (q.app U₁.unop t) :=
          congrArg (fun m => m t) (q.c.naturality h)
        change (qj.app ((TopologicalSpace.Opens.map hbase_inv).obj U₂.unop))
            (Classical.choose (hsub_ij' U₂.unop (V.presheaf.map h t))) =
          (qj.app ((TopologicalSpace.Opens.map hbase_inv).obj U₂.unop))
            (Vj.presheaf.map ((TopologicalSpace.Opens.map hbase_inv).map h.unop).op
              (Classical.choose (hsub_ij' U₁.unop t)))
        rw [Classical.choose_spec (hsub_ij' U₂.unop _), hnat1,
          Classical.choose_spec (hsub_ij' U₁.unop t), hnat2]
        have hL : (P i j).presheaf.map (eqToHom (hpre_eq_symm U₂.unop).symm).op
              ((P i j).presheaf.map ((TopologicalSpace.Opens.map q.base).map h.unop).op
                (q.app U₁.unop t)) =
            (q.app U₁.unop ≫ (P i j).presheaf.map
              (((TopologicalSpace.Opens.map q.base).map h.unop).op ≫
                (eqToHom (hpre_eq_symm U₂.unop).symm).op)) t := by
          simp only [CommRingCat.comp_apply, Functor.map_comp]
        have hR : (P i j).presheaf.map ((TopologicalSpace.Opens.map qj.base).map
                ((TopologicalSpace.Opens.map hbase_inv).map h.unop)).op
              ((P i j).presheaf.map (eqToHom (hpre_eq_symm U₁.unop).symm).op
                (q.app U₁.unop t)) =
            (q.app U₁.unop ≫ (P i j).presheaf.map
              ((eqToHom (hpre_eq_symm U₁.unop).symm).op ≫
                ((TopologicalSpace.Opens.map qj.base).map
                  ((TopologicalSpace.Opens.map hbase_inv).map h.unop)).op)) t := by
          rw [show (P i j).presheaf.map
                ((eqToHom (hpre_eq_symm U₁.unop).symm).op ≫
                  ((TopologicalSpace.Opens.map qj.base).map
                    ((TopologicalSpace.Opens.map hbase_inv).map h.unop)).op) =
              (P i j).presheaf.map (eqToHom (hpre_eq_symm U₁.unop).symm).op ≫
                (P i j).presheaf.map ((TopologicalSpace.Opens.map qj.base).map
                  ((TopologicalSpace.Opens.map hbase_inv).map h.unop)).op from
            (P i j).presheaf.map_comp _ _]
          rfl
        rw [hL, hR]
        exact congrArg (fun k => (q.app U₁.unop ≫ (P i j).presheaf.map k) t)
          (Subsingleton.elim _ _) }
  let φP : V.toPresheafedSpace ⟶ Vj.toPresheafedSpace := { base := hbase, c := c }
  let ψP : Vj.toPresheafedSpace ⟶ V.toPresheafedSpace := { base := hbase_inv, c := c_inv }
  have hcomp_id_base : hbase ≫ hbase_inv = 𝟙 V.toTopCat := by
    ext v; exact htop.left_inv v
  have hcomp_id_base' : hbase_inv ≫ hbase = 𝟙 Vj.toTopCat := by
    ext v; exact htop.right_inv v
  have hφψP : φP ≫ ψP = 𝟙 V.toPresheafedSpace := by
    apply PresheafedSpace.Hom.ext (φP ≫ ψP) (𝟙 V.toPresheafedSpace) hcomp_id_base
    ext W t
    apply hqapp_inj
    have h1 := Classical.choose_spec (hsub_ji' ((TopologicalSpace.Opens.map hbase_inv).obj W.unop)
      (Classical.choose (hsub_ij' W.unop t)))
    have h2 := Classical.choose_spec (hsub_ij' W.unop t)
    have hW_eq : W.unop =
        (TopologicalSpace.Opens.map hbase).obj
          ((TopologicalSpace.Opens.map hbase_inv).obj W.unop) := by
      ext v
      show v ∈ W.unop ↔ htop.symm (htop v) ∈ W.unop
      rw [show htop.symm (htop v) = v from htop.left_inv v]
    have hn : q.app W.unop
        (V.presheaf.map (eqToHom hW_eq).op
          (Classical.choose (hsub_ji' ((TopologicalSpace.Opens.map hbase_inv).obj W.unop)
            (Classical.choose (hsub_ij' W.unop t))))) =
      (P i j).presheaf.map ((TopologicalSpace.Opens.map q.base).map (eqToHom hW_eq)).op
        (q.app ((TopologicalSpace.Opens.map hbase).obj
            ((TopologicalSpace.Opens.map hbase_inv).obj W.unop))
          (Classical.choose (hsub_ji' ((TopologicalSpace.Opens.map hbase_inv).obj W.unop)
            (Classical.choose (hsub_ij' W.unop t))))) :=
      NatTrans.naturality_apply q.c (eqToHom hW_eq).op _
    simp only [NatTrans.comp_app, CommRingCat.comp_apply, Functor.whiskerRight_app]
    have hmap_eq : ∀ (k : op ((TopologicalSpace.Opens.map hbase).obj
          ((TopologicalSpace.Opens.map hbase_inv).obj W.unop)) ⟶ op W.unop),
        q.app W.unop (V.presheaf.map k
          (Classical.choose (hsub_ji' ((TopologicalSpace.Opens.map hbase_inv).obj W.unop)
            (Classical.choose (hsub_ij' W.unop t))))) =
        q.app W.unop t := by
      intro k
      rw [show k = (eqToHom hW_eq).op from Subsingleton.elim _ _, hn, h1, h2]
      have h3 : (P i j).presheaf.map ((TopologicalSpace.Opens.map q.base).map (eqToHom hW_eq)).op
            ((P i j).presheaf.map (eqToHom (hpre_eq _).symm).op
              ((P i j).presheaf.map (eqToHom (hpre_eq_symm W.unop).symm).op (q.app W.unop t))) =
          (q.app W.unop ≫ (P i j).presheaf.map
            ((eqToHom (hpre_eq_symm W.unop).symm).op ≫ (eqToHom (hpre_eq _).symm).op ≫
              ((TopologicalSpace.Opens.map q.base).map (eqToHom hW_eq)).op)) t := by
        have hm : (P i j).presheaf.map (eqToHom (hpre_eq_symm W.unop).symm).op ≫
            (P i j).presheaf.map (eqToHom (hpre_eq _).symm).op ≫
            (P i j).presheaf.map ((TopologicalSpace.Opens.map q.base).map (eqToHom hW_eq)).op =
          (P i j).presheaf.map ((eqToHom (hpre_eq_symm W.unop).symm).op ≫
            (eqToHom (hpre_eq _).symm).op ≫
            ((TopologicalSpace.Opens.map q.base).map (eqToHom hW_eq)).op) := by
          rw [(P i j).presheaf.map_comp]
          congr 1
          exact ((P i j).presheaf.map_comp _ _).symm
        exact ConcreteCategory.congr_hom hm (q.app W.unop t)
      rw [h3]
      have hcomp : ∀ (f : op (q ⁻¹ᵁ W.unop) ⟶ op (q ⁻¹ᵁ W.unop)),
          (q.app W.unop ≫ (P i j).presheaf.map f) t = q.app W.unop t := by
        intro f
        rw [show f = 𝟙 _ from Subsingleton.elim f (𝟙 _), (P i j).presheaf.map_id, Category.comp_id]
      exact hcomp _
    exact hmap_eq _
  have hψφP : ψP ≫ φP = 𝟙 Vj.toPresheafedSpace := by
    apply PresheafedSpace.Hom.ext (ψP ≫ φP) (𝟙 Vj.toPresheafedSpace) hcomp_id_base'
    ext W' s
    apply hqjapp_inj
    have h1 := Classical.choose_spec (hsub_ij' ((TopologicalSpace.Opens.map hbase).obj W'.unop)
      (Classical.choose (hsub_ji' W'.unop s)))
    have h2 := Classical.choose_spec (hsub_ji' W'.unop s)
    have hW'_eq : W'.unop =
        (TopologicalSpace.Opens.map hbase_inv).obj
          ((TopologicalSpace.Opens.map hbase).obj W'.unop) := by
      ext v
      show v ∈ W'.unop ↔ htop (htop.symm v) ∈ W'.unop
      rw [show htop (htop.symm v) = v from htop.right_inv v]
    have hn : qj.app W'.unop
        (Vj.presheaf.map (eqToHom hW'_eq).op
          (Classical.choose (hsub_ij' ((TopologicalSpace.Opens.map hbase).obj W'.unop)
            (Classical.choose (hsub_ji' W'.unop s))))) =
      (P i j).presheaf.map ((TopologicalSpace.Opens.map qj.base).map (eqToHom hW'_eq)).op
        (qj.app ((TopologicalSpace.Opens.map hbase_inv).obj
            ((TopologicalSpace.Opens.map hbase).obj W'.unop))
          (Classical.choose (hsub_ij' ((TopologicalSpace.Opens.map hbase).obj W'.unop)
            (Classical.choose (hsub_ji' W'.unop s))))) :=
      NatTrans.naturality_apply qj.c (eqToHom hW'_eq).op _
    simp only [NatTrans.comp_app, CommRingCat.comp_apply, Functor.whiskerRight_app]
    have hmap_eq : ∀ (k : op ((TopologicalSpace.Opens.map hbase_inv).obj
          ((TopologicalSpace.Opens.map hbase).obj W'.unop)) ⟶ op W'.unop),
        qj.app W'.unop (Vj.presheaf.map k
          (Classical.choose (hsub_ij' ((TopologicalSpace.Opens.map hbase).obj W'.unop)
            (Classical.choose (hsub_ji' W'.unop s))))) =
        qj.app W'.unop s := by
      intro k
      rw [show k = (eqToHom hW'_eq).op from Subsingleton.elim _ _, hn, h1, h2]
      have h3 : (P i j).presheaf.map ((TopologicalSpace.Opens.map qj.base).map (eqToHom hW'_eq)).op
            ((P i j).presheaf.map (eqToHom (hpre_eq_symm _).symm).op
              ((P i j).presheaf.map (eqToHom (hpre_eq W'.unop).symm).op (qj.app W'.unop s))) =
          (qj.app W'.unop ≫ (P i j).presheaf.map
            ((eqToHom (hpre_eq W'.unop).symm).op ≫ (eqToHom (hpre_eq_symm _).symm).op ≫
              ((TopologicalSpace.Opens.map qj.base).map (eqToHom hW'_eq)).op)) s := by
        have hm : (P i j).presheaf.map (eqToHom (hpre_eq W'.unop).symm).op ≫
            (P i j).presheaf.map (eqToHom (hpre_eq_symm _).symm).op ≫
            (P i j).presheaf.map ((TopologicalSpace.Opens.map qj.base).map (eqToHom hW'_eq)).op =
          (P i j).presheaf.map ((eqToHom (hpre_eq W'.unop).symm).op ≫
            (eqToHom (hpre_eq_symm _).symm).op ≫
            ((TopologicalSpace.Opens.map qj.base).map (eqToHom hW'_eq)).op) := by
          rw [(P i j).presheaf.map_comp]
          congr 1
          exact ((P i j).presheaf.map_comp _ _).symm
        exact ConcreteCategory.congr_hom hm (qj.app W'.unop s)
      rw [h3]
      have hcomp : ∀ (f : op (qj ⁻¹ᵁ W'.unop) ⟶ op (qj ⁻¹ᵁ W'.unop)),
          (qj.app W'.unop ≫ (P i j).presheaf.map f) s = qj.app W'.unop s := by
        intro f
        rw [show f = 𝟙 _ from Subsingleton.elim f (𝟙 _), (P i j).presheaf.map_id, Category.comp_id]
      exact hcomp _
    exact hmap_eq _
  haveI : IsIso φP := ⟨⟨ψP, hφψP, hψφP⟩⟩
  haveI : IsIso ψP := ⟨⟨φP, hψφP, hφψP⟩⟩
  have hlocal_of_bij : ∀ {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B),
      Function.Bijective f → IsLocalHom f := fun f hf =>
    ⟨fun a ha => by
      obtain ⟨b, hb⟩ := hf.2 (↑ha.unit⁻¹)
      have hab : a * b = 1 := hf.1 (by simp [map_mul, hb, IsUnit.mul_val_inv])
      exact isUnit_iff_exists_inv.mpr ⟨b, hab⟩⟩
  let φ : V ⟶ Vj :=
    Scheme.Hom.mk (LocallyRingedSpace.Hom.mk φP fun x =>
      hlocal_of_bij (CommRingCat.Hom.hom (φP.stalkMap x))
        (ConcreteCategory.bijective_of_isIso (φP.stalkMap x)))
  let ψ : Vj ⟶ V :=
    Scheme.Hom.mk (LocallyRingedSpace.Hom.mk ψP fun x =>
      hlocal_of_bij (CommRingCat.Hom.hom (ψP.stalkMap x))
        (ConcreteCategory.bijective_of_isIso (ψP.stalkMap x)))
  have hφψ : φ ≫ ψ = 𝟙 V := by
    apply Scheme.Hom.ext'
    exact (LocallyRingedSpace.Hom.mk.injEq _ _ _ _).mpr hφψP
  have hψφ : ψ ≫ φ = 𝟙 Vj := by
    apply Scheme.Hom.ext'
    exact (LocallyRingedSpace.Hom.mk.injEq _ _ _ _).mpr hψφP
  haveI : IsIso φ := ⟨⟨ψ, hφψ, hψφ⟩⟩
  have hqφ : q ≫ φ = qj := by
    have hb : (q ≫ φ).base = qj.base := by
      ext p; exact hfun_q p
    refine Scheme.Hom.ext hb ?_
    intro W'
    ext s
    have h1 := Classical.choose_spec (hsub_ji' W' s)
    change (P i j).presheaf.map (eqToHom _).op
      ((q.app ((TopologicalSpace.Opens.map hbase).obj W'))
        (Classical.choose (hsub_ji' W' s))) = qj.app W' s
    rw [h1]
    change (qj.app W' ≫ (P i j).presheaf.map (eqToHom (hpre_eq W').symm).op ≫
      (P i j).presheaf.map (eqToHom _).op) s = qj.app W' s
    rw [← (P i j).presheaf.map_comp]
    have hcomp : ∀ (f : op (qj ⁻¹ᵁ W') ⟶ op (qj ⁻¹ᵁ W')),
        (qj.app W' ≫ (P i j).presheaf.map f) s = qj.app W' s := by
      intro f
      rw [show f = 𝟙 _ from Subsingleton.elim f (𝟙 _), (P i j).presheaf.map_id, Category.comp_id]
    exact hcomp _
  haveI : IsOpenImmersion (φ ≫ fj) := by
    haveI : IsOpenImmersion φ := IsOpenImmersion.of_isIso φ
    exact MorphismProperty.comp_mem _ φ fj inferInstance inferInstance
  refine ⟨φ ≫ fj, inferInstance, ?_⟩
  rw [← Category.assoc, hqφ, hfac2]
