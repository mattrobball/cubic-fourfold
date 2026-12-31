module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_deformation_space
public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists.api
import HodgeAtoms.Nodes.«def».chow.deformation_space.zero_section
import HodgeAtoms.Nodes.«def».chow.stack_deformation_base_change.centre_ideal
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.common_chart_equivalence
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space.geometry.open_part_product
import HodgeAtoms.Nodes.«def».chow.stack_deformation_space_exists.mono_lift
import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_iso_bottom
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_mixed_functoriality_public.property_transfer
import HodgeAtoms.Nodes.«def».chow.eg_pair_pullbacks_bijective.common_open_bundle.scheme_fibre
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.etale_quotient_chart.affine_atlas
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open_public.fullSubstackLift
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.generic_stabilizer_order.open_substack_of_open_public.fullSubstackLift.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.strongTrans_eq_of_pt
import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction
import HodgeAtoms.Nodes.Concepts.scheme_pullback_is_two_cartesian
import HodgeAtoms.Nodes.Concepts.stack_two_fibre_product_cartesian_cell
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.flat_proper_base_change.coefficient.is_two_cartesian_paste_cancel_scheme
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.schemeStackMap_comp_eq

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A chart of the fibre product `Z ×_B G` over a chart `t : T ⟶ Z` given by the fibre product
of schemes `V = T ×_B G`: the lift of the chart is an equivalence onto the pullback of `t`. -/
private theorem isEquivalence_lift_fibreProduct_chart {Z : StackInGroupoids.{u}}
    {B G T V : Scheme.{u}} (q : StackInGroupoids.Hom Z (schemeStack B)) (r : G ⟶ B)
    (t : StackInGroupoids.Hom (schemeStack T) Z) (s : T ⟶ B)
    (hs : t.vcomp q = schemeStackMap s) (g : V ⟶ T) (β : V ⟶ G) (hpb : IsPullback g β s r)
    (F : StackInGroupoids.Hom (schemeStack V) (twoFibreProductStack q (schemeStackMap r)))
    (hF : ∀ (S : Scheme.{u}) (v : S ⟶ V),
      (((F.app (.mk (op S))).toFunctor.obj ⟨⟨v⟩⟩).snd).down.as = v ≫ β)
    (c : @Iso ((schemeStack V).toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (F.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q (schemeStackMap r)))
      ((schemeStackMap g).vcomp t)) :
    ∀ b : Scheme.{u}ᵒᵖ, ((TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
      (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q (schemeStackMap r)) t F
      (schemeStackMap g) c).app ⟨b⟩).toFunctor.IsEquivalence := by
  rintro ⟨S⟩
  let L := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u}
    (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} q (schemeStackMap r)) t F (schemeStackMap g) c
  have hdisc : ∀ {W : Scheme.{u}}
      {o o' : (schemeStack W).toSchPseudofunctor.obj (.mk (op S))} (m n : o ⟶ o'), m = n := by
    intro W o o' m n
    exact @Subsingleton.elim (o.down ⟶ o'.down) _ m n
  have hobj : ∀ {W : Scheme.{u}} {v v' : S ⟶ W}
      (_ : (show (schemeStack W).toSchPseudofunctor.obj (.mk (op S)) from ⟨⟨v⟩⟩) ⟶ ⟨⟨v'⟩⟩),
        v = v' := by
    intro W v v' m
    exact Discrete.eq_of_hom m
  let cv (v : (schemeStack V).toSchPseudofunctor.obj (.mk (op S))) :=
    ((L.app (.mk (op S))).toFunctor.obj v).iso
  have : (L.app (.mk (op S))).toFunctor.Faithful := ⟨fun _ => hdisc _ _⟩
  have : (L.app (.mk (op S))).toFunctor.Full := by
    refine ⟨fun {v v'} m => ?_⟩
    have h1 : v.down.as ≫ g = v'.down.as ≫ g := hobj m.snd
    have h2 : v.down.as ≫ β = v'.down.as ≫ β :=
      (hF S v.down.as).symm.trans ((hobj m.fst.snd).trans (hF S v'.down.as))
    have h : v = v' := ULift.ext (Discrete.ext (hpb.hom_ext h1 h2))
    subst h
    refine ⟨𝟙 _, ?_⟩
    refine ((L.app (.mk (op S))).toFunctor.map_id _).trans ?_
    have hsnd : m.snd = 𝟙 _ := hdisc _ _
    have hw := m.w
    rw [hsnd] at hw
    erw [CategoryTheory.Functor.map_id, Category.comp_id] at hw
    have hfst : m.fst.fst = 𝟙 _ := by
      refine (cancel_mono ((L.app (.mk (op S))).toFunctor.obj v).iso.hom).1 ?_
      exact hw.trans (Category.id_comp _).symm
    refine CategoricalPullback.hom_ext ?_ (hsnd.symm)
    exact CategoricalPullback.hom_ext hfst.symm (hdisc _ _)
  have : (L.app (.mk (op S))).toFunctor.EssSurj := by
    refine ⟨fun Q => ?_⟩
    let g' : S ⟶ G := Q.fst.snd.down.as
    let w : S ⟶ T := Q.snd.down.as
    have h : w ≫ s = g' ≫ r := by
      have h1 : ((q.app (.mk (op S))).toFunctor.obj Q.fst.fst).down.as = g' ≫ r :=
        hobj Q.fst.iso.hom
      have h2 : ((q.app (.mk (op S))).toFunctor.obj Q.fst.fst).down.as =
          ((q.app (.mk (op S))).toFunctor.obj ((t.app (.mk (op S))).toFunctor.obj Q.snd)).down.as :=
        hobj ((q.app (.mk (op S))).toFunctor.map Q.iso.hom)
      have h3 : ((q.app (.mk (op S))).toFunctor.obj
          ((t.app (.mk (op S))).toFunctor.obj Q.snd)).down.as = w ≫ s :=
        congrArg (fun η : (schemeStack T).toSchPseudofunctor ⟶
          (schemeStack B).toSchPseudofunctor =>
            ((η.app (.mk (op S))).toFunctor.obj Q.snd).down.as) hs
      exact (h3.symm.trans h2.symm).trans h1
    let v : (schemeStack V).toSchPseudofunctor.obj (.mk (op S)) := ⟨⟨hpb.lift w g' h⟩⟩
    have er1 : ((schemeStackMap g).app (.mk (op S))).toFunctor.obj v = Q.snd :=
      ULift.ext (Discrete.ext (hpb.lift_fst w g' h))
    have er2 : ((F.app (.mk (op S))).toFunctor.obj v).snd = Q.fst.snd :=
      ULift.ext (Discrete.ext ((hF S _).trans (hpb.lift_snd w g' h)))
    let er := eqToIso er1
    let a := cv v ≪≫ (t.app (.mk (op S))).toFunctor.mapIso er ≪≫ Q.iso.symm
    let el : (F.app (.mk (op S))).toFunctor.obj v ≅ Q.fst :=
      CategoricalPullback.mkIso a (eqToIso er2) (by
        exact hdisc _ _)
    refine ⟨v, ⟨CategoricalPullback.mkIso el er ?_⟩⟩
    change a.hom ≫ Q.iso.hom = (cv v).hom ≫ (t.app (.mk (op S))).toFunctor.map er.hom
    simp only [a, Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    rfl
  exact { }

/-- A point of the total space of a stack deformation space avoids the zero fibre exactly when
its parameter lies in the part `t ≠ 0` of the affine line. -/
private theorem mem_openComplement_iff_parameter {B : Scheme.{u}} {W Z : StackOver B}
    {w : StackOver.Hom W Z} (D : StackDeformationSpace w) (T : Scheme.{u})
    (x : D.total.X.toSchPseudofunctor.obj ⟨op T⟩) :
    (D.zero.openComplementObjects D.total.X).prop ⟨op T⟩ x ↔
      Set.range (((D.parameter.app ⟨op T⟩).toFunctor.obj x).down.as).base ⊆
        ((𝔸(PUnit.{u + 1}; B)).basicOpen (AffineSpace.coord B PUnit.unit) :
          Set (𝔸(PUnit.{u + 1}; B))) := by
  let q : T ⟶ 𝔸(PUnit.{u + 1}; B) := ((D.parameter.app ⟨op T⟩).toFunctor.obj x).down.as
  let G := (𝔸(PUnit.{u + 1}; B)).basicOpen (AffineSpace.coord B PUnit.unit)
  let zs : B ⟶ 𝔸(PUnit.{u + 1}; B) := AffineSpace.homOfVector (𝟙 B) fun _ => 0
  have hpt : ∀ (K : Type u) [Field K] (f : Spec (.of K) ⟶ T),
      ((D.parameter.app ⟨op (Spec (.of K))⟩).toFunctor.obj
        ((D.total.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x)).down.as = f ≫ q :=
    fun K _ f => schemeStackHom_pt_map D.parameter f.op.toLoc x
  have hobj : ∀ {S E : Scheme.{u}} {v v' : S ⟶ E}
      (_ : (show (schemeStack E).toSchPseudofunctor.obj (.mk (op S)) from ⟨⟨v⟩⟩) ⟶ ⟨⟨v'⟩⟩),
        v = v' := by
    intro S E v v' m
    exact Discrete.eq_of_hom m
  obtain ⟨cell, hlift⟩ := D.zero_isFibre.exists_lift_isEquivalence
  constructor
  · intro hx
    rintro _ ⟨t, rfl⟩
    by_contra ht
    let K := T.residueField t
    let f : Spec (.of K) ⟶ T := T.fromSpecResidueField t
    have h0 : (f ≫ q).appTop (AffineSpace.coord B PUnit.unit) = 0 := by
      by_contra hne
      have hK : IsField Γ(Spec (.of K), ⊤) :=
        MulEquiv.isField (Field.toIsField K)
          (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.toMulEquiv
      have hu : IsUnit ((f ≫ q).appTop (AffineSpace.coord B PUnit.unit)) := by
        obtain ⟨y, hy⟩ := hK.mul_inv_cancel hne
        exact IsUnit.of_mul_eq_one y hy
      have htop : (f ≫ q) ⁻¹ᵁ G = ⊤ :=
        (Scheme.preimage_basicOpen_top _ _).trans (Scheme.basicOpen_of_isUnit _ hu)
      have hs : (default : Spec (.of K)) ∈ (f ≫ q) ⁻¹ᵁ G := by
        rw [htop]
        trivial
      apply ht
      have h1 : (f ≫ q) (default : Spec (.of K)) = q t := by
        rw [Scheme.Hom.comp_apply]
        exact congrArg q (T.fromSpecResidueField_apply t _)
      rw [← h1]
      exact hs
    have hz : f ≫ q = (f ≫ q ≫ (𝔸(PUnit.{u + 1}; B) ↘ B)) ≫ zs := by
      refine (eq_zeroSection_of_coord_eq_zero (f ≫ q) fun k => ?_).trans ?_
      · exact h0
      · simp only [Category.assoc]
        rfl
    let y := (D.total.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x
    let b₀ : (schemeStack B).toSchPseudofunctor.obj (.mk (op (Spec (.of K)))) :=
      ⟨⟨f ≫ q ≫ (𝔸(PUnit.{u + 1}; B) ↘ B)⟩⟩
    have e : ((schemeStackMap zs).app (.mk (op (Spec (.of K))))).toFunctor.obj b₀ =
        (D.parameter.app (.mk (op (Spec (.of K))))).toFunctor.obj y :=
      ULift.ext (Discrete.ext (hz.symm.trans (hpt K f).symm))
    let L := TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} (schemeStackMap zs) D.parameter
      (D.zero.toStackOver D.total).toBase (D.zero.inclusionOver D.total).left cell
    have : (L.app (.mk (op (Spec (.of K))))).toFunctor.IsEquivalence :=
      hlift (op (Spec (.of K)))
    let Q : CategoricalPullback ((schemeStackMap zs).app (.mk (op (Spec (.of K))))).toFunctor
        (D.parameter.app (.mk (op (Spec (.of K))))).toFunctor := ⟨b₀, y, eqToIso e⟩
    let z := (L.app (.mk (op (Spec (.of K))))).toFunctor.objPreimage Q
    have i := (CategoricalPullback.π₂ _ _).mapIso
      ((L.app (.mk (op (Spec (.of K))))).toFunctor.objObjPreimageIso Q)
    let P : D.total.X.toSchPseudofunctor.ObjectProperty := D.zero.objects
    have : (P.prop ⟨op (Spec (.of K))⟩).IsClosedUnderIsomorphisms :=
      D.zero.isClosedUnderIsomorphisms.isClosedUnderIsomorphisms _
    have i' : z.obj ≅ y := i
    exact hx K f ((P.prop ⟨op (Spec (.of K))⟩).prop_of_iso i' z.property)
  · intro hx K _ f hf
    let P : D.total.X.toSchPseudofunctor.ObjectProperty := D.zero.objects
    let y := (D.total.X.toSchPseudofunctor.map f.op.toLoc).toFunctor.obj x
    let z : (D.zero.toStackOver D.total).X.toSchPseudofunctor.obj (.mk (op (Spec (.of K)))) :=
      ⟨y, hf⟩
    have h1 := (Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp cell
      (.mk (op (Spec (.of K)))))).app z
    let h₀ : Spec (.of K) ⟶ B :=
      (((D.zero.toStackOver D.total).toBase.app (.mk (op (Spec (.of K))))).toFunctor.obj z).down.as
    have h2 : h₀ ≫ zs = f ≫ q := (hobj h1.hom).trans (hpt K f)
    have hs : (f ≫ q) (default : Spec (.of K)) ∈ G := hx ⟨f default, rfl⟩
    have hbot : (h₀ ≫ zs) ⁻¹ᵁ G = ⊥ := by
      have hz : zs ⁻¹ᵁ G = ⊥ := by
        refine (Scheme.preimage_basicOpen_top _ _).trans ?_
        rw [show zs.appTop (AffineSpace.coord B PUnit.unit) = 0 from
          AffineSpace.homOfVector_appTop_coord _ _ _]
        exact B.basicOpen_zero _
      rw [Scheme.Hom.comp_preimage, hz]
      rfl
    have hmem : (default : Spec (.of K)) ∈ (h₀ ≫ zs) ⁻¹ᵁ G := by
      rw [h2]
      exact hs
    rw [hbot] at hmem
    exact hmem

/-- The parameter of the open complement of the zero fibre, as a morphism to the affine line
minus the origin. -/
private noncomputable def openPartParameter {B : Scheme.{u}} {W Z : StackOver B} {w : StackOver.Hom W Z}
    (D : StackDeformationSpace w) :
    StackInGroupoids.Hom (D.zero.openComplement D.total).1.X
      (schemeStack ((𝔸(PUnit.{u + 1}; B)).basicOpen
        (AffineSpace.coord B PUnit.unit)).toScheme) :=
  let G := (𝔸(PUnit.{u + 1}; B)).basicOpen (AffineSpace.coord B PUnit.unit)
  let U := (D.zero.openComplement D.total).1
  let j := (D.zero.openComplement D.total).2
  let qp (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : U.X.toSchPseudofunctor.obj V) :
      V.as.unop ⟶ 𝔸(PUnit.{u + 1}; B) :=
    ((D.parameter.app V).toFunctor.obj ((j.left.app V).toFunctor.obj x)).down.as
  have hrange : ∀ V x, Set.range (qp V x).base ⊆ Set.range G.ι.base := fun V x =>
    ((mem_openComplement_iff_parameter D V.as.unop ((j.left.app V).toFunctor.obj x)).1
      x.property).trans (Scheme.Opens.range_ι G).symm.subset
  HodgeAtoms.schemeStackHomOfPoints (K := U.X)
    (fun V x => IsOpenImmersion.lift G.ι (qp V x) (hrange V x))
    (fun V {x y} m => (cancel_mono G.ι).1 ((IsOpenImmersion.lift_fac _ _ _).trans
      ((show qp V x = qp V y from Discrete.eq_of_hom
        ((D.parameter.app V).toFunctor.map ((j.left.app V).toFunctor.map m))).trans
        (IsOpenImmersion.lift_fac _ _ _).symm)))
    (fun v x => (cancel_mono G.ι).1 ((IsOpenImmersion.lift_fac _ _ _).trans
      ((schemeStackHom_pt_map (j.left.vcomp D.parameter) v x).trans
        ((congrArg (v.as.unop ≫ ·) (IsOpenImmersion.lift_fac _ _ _).symm).trans
          (Category.assoc _ _ _).symm))))

private theorem openPartParameter_comp {B : Scheme.{u}} {W Z : StackOver B}
    {w : StackOver.Hom W Z} (D : StackDeformationSpace w) :
    (openPartParameter D).vcomp (schemeStackMap ((𝔸(PUnit.{u + 1}; B)).basicOpen
        (AffineSpace.coord B PUnit.unit)).ι) =
      (D.zero.openComplement D.total).2.left.vcomp D.parameter := by
  refine strongTrans_eq_of_pt fun S x => ?_
  exact IsOpenImmersion.lift_fac _ _ _

/-- The open complement of the zero fibre in a stack deformation space of a closed immersion over
a field is the product of the target with the affine line minus the origin. -/
@[blueprint "stack_deformation_open_part_product"]
theorem exists_isTwoCartesian_openPart {k : Type u} [Field k]
    {W Z : StackOver (Spec (CommRingCat.of k))} (w : StackOver.Hom W Z)
    (hZ : IsSeparatedDMFiniteType Z) (D : StackDeformationSpace w) :
    let B := Spec (CommRingCat.of k)
    let G := (𝔸(PUnit.{u + 1}; B)).basicOpen (AffineSpace.coord B PUnit.unit)
    let U := (D.zero.openComplement D.total).1
    let j := (D.zero.openComplement D.total).2
    ∃ b : StackInGroupoids.Hom U.X (schemeStack G.toScheme),
      b.vcomp (schemeStackMap G.ι) = j.left.vcomp D.parameter ∧
      IsTwoCartesian D.openProjection.left b Z.toBase
        (schemeStackMap (G.ι ≫ (𝔸(PUnit.{u + 1}; B) ↘ B))) := by
  intro B G U j
  let P := D.zero.openComplementObjects D.total.X
  have hobj : ∀ {S E : Scheme.{u}} {v v' : S ⟶ E}
      (_ : (show (schemeStack E).toSchPseudofunctor.obj (.mk (op S)) from ⟨⟨v⟩⟩) ⟶ ⟨⟨v'⟩⟩),
        v = v' := by
    intro S E v v' m
    exact Discrete.eq_of_hom m
  let b : StackInGroupoids.Hom U.X (schemeStack G.toScheme) := openPartParameter D
  have hb : b.vcomp (schemeStackMap G.ι) = j.left.vcomp D.parameter := openPartParameter_comp D
  refine ⟨b, hb, ?_⟩
  -- a chart of the deformation space over an étale atlas of the target
  obtain ⟨T, p, hAff, hlft, hE, hS⟩ := exists_affine_etale_atlas Z hZ.1 hZ.2.2
  have hsm : IsRepresentableWith (HoldsViaSome @Smooth) p.left :=
    ⟨hE.1, hE.2.1, fun T' s => by
      obtain ⟨R, π, hπ⟩ := hE.2.2 T' s
      exact ⟨R, π, @AlgebraicGeometry.Etale.instSmooth _ _ _ hπ⟩⟩
  obtain ⟨Uc, i, jc, hi, hcart⟩ := exists_scheme_closed_chart w.left D.centreClosed p.left
  obtain ⟨ad, had, hpar⟩ := D.chart T p hE Uc i jc hcart
  let d := Scheme.IdealSheafData.deformationSpace i.ker
  let π : d.left ⟶ 𝔸(PUnit.{u + 1}; B) := d.hom ≫ AffineSpace.map PUnit.{u + 1} T.hom
  let ι := (π ⁻¹ᵁ G).ι
  let β := π ∣_ G
  let g := ι ≫ d.hom ≫ (𝔸(PUnit.{u + 1}; T.left) ↘ T.left)
  have hpb : IsPullback g β T.hom (G.ι ≫ (𝔸(PUnit.{u + 1}; B) ↘ B)) :=
    isPullback_deformationSpace_openPart T.hom i.ker
  have hβ : β ≫ G.ι = ι ≫ π := morphismRestrict_ι π G
  have hparpt : ∀ (S : Scheme.{u}) (v : S ⟶ d.left),
      ((D.parameter.app (.mk (op S))).toFunctor.obj
        ((ad.app (.mk (op S))).toFunctor.obj ⟨⟨v⟩⟩)).down.as = v ≫ π := fun S v =>
    congrArg (fun η : (schemeStack d.left).toSchPseudofunctor ⟶
      (schemeStack 𝔸(PUnit.{u + 1}; B)).toSchPseudofunctor =>
        ((η.app (.mk (op S))).toFunctor.obj ⟨⟨v⟩⟩).down.as) hpar
  have hmem : ∀ (S : Scheme.{u}) (v : S ⟶ (π ⁻¹ᵁ G : Scheme)),
      P.prop ⟨op S⟩ ((ad.app (.mk (op S))).toFunctor.obj ⟨⟨v ≫ ι⟩⟩) := by
    intro S v
    refine (mem_openComplement_iff_parameter D S _).2 ?_
    rw [hparpt, Category.assoc, ← hβ, ← Category.assoc]
    rintro _ ⟨s, rfl⟩
    exact ((v ≫ β) s).2
  let a : StackInGroupoids.Hom (schemeStack (π ⁻¹ᵁ G : Scheme)) U.X :=
    IntegralSubstack.fullSubstackLift P (D.zero.openComplement_isStack D.total.X)
      ((schemeStackMap ι).vcomp ad) (fun V v => hmem V.as.unop v.down.as)
  have haj : a.vcomp j.left = (schemeStackMap ι).vcomp ad :=
    IntegralSubstack.fullSubstackLift_comp_ι P (D.zero.openComplement_isStack D.total.X)
      ((schemeStackMap ι).vcomp ad) (fun V v => hmem V.as.unop v.down.as)
  have hab : a.vcomp b = schemeStackMap β := by
    refine strongTrans_eq_of_pt fun S v => ?_
    refine (cancel_mono G.ι).1 ?_
    refine (congrArg (fun η : (schemeStack (π ⁻¹ᵁ G : Scheme)).toSchPseudofunctor ⟶
      (schemeStack 𝔸(PUnit.{u + 1}; B)).toSchPseudofunctor =>
        ((η.app (.mk (op S))).toFunctor.obj v).down.as)
          (congrArg (a.vcomp) hb)).trans ?_
    refine (congrArg (fun η : (schemeStack (π ⁻¹ᵁ G : Scheme)).toSchPseudofunctor ⟶
      D.total.X.toSchPseudofunctor =>
        ((D.parameter.app (.mk (op S))).toFunctor.obj
          ((η.app (.mk (op S))).toFunctor.obj v)).down.as) haj).trans ?_
    refine (hparpt S (v.down.as ≫ ι)).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    rw [← hβ]
    exact (Category.assoc _ _ _).symm
  have hU : IsTwoCartesian b j.left (schemeStackMap G.ι) D.parameter := by
    refine isTwoCartesian_of_mono_fibre G.ι D.parameter j.left (fun S => ?_) b hb
      (fun S x h hh => ?_)
    · exact ⟨(P.prop ⟨op S⟩).faithful_ι, (P.prop ⟨op S⟩).full_ι⟩
    · refine ⟨⟨x, (mem_openComplement_iff_parameter D S x).2 ?_⟩, ⟨Iso.refl _⟩⟩
      rw [← hh]
      rintro _ ⟨s, rfl⟩
      exact (h s).2
  have hV : IsTwoCartesian a (schemeStackMap ι) j.left ad := by
    refine isTwoCartesian_paste_cancel_scheme (𝔸(PUnit.{u + 1}; B))
      (topR := b) (mid := j.left) (right := schemeStackMap G.ι) (botR := D.parameter)
      (topO := schemeStackMap β) (botO := schemeStackMap π) hab.symm hpar.symm hU
      (schemePullbackIsTwoCartesian (isPullback_morphismRestrict π G)) (eqToIso haj)
  have h3 := isTwoCartesian_paste_left (isTwoCartesian_swap had) (isTwoCartesian_swap hV)
    rfl rfl
  have hF0 : D.openProjection.left.vcomp Z.toBase =
      b.vcomp (schemeStackMap (G.ι ≫ (𝔸(PUnit.{u + 1}; B) ↘ B))) := by
    refine strongTrans_eq_of_pt fun S x => ?_
    have h1 : D.projection.left.vcomp Z.toBase = D.total.toBase := Over.w D.projection
    have h2 : (((D.total.toBase.app (.mk (op S))).toFunctor.obj
        ((j.left.app (.mk (op S))).toFunctor.obj x)).down.as : S ⟶ B) =
        ((D.parameter.app (.mk (op S))).toFunctor.obj
          ((j.left.app (.mk (op S))).toFunctor.obj x)).down.as ≫ (𝔸(PUnit.{u + 1}; B) ↘ B) :=
      (congrArg (fun η : D.total.X.toSchPseudofunctor ⟶ (schemeStack B).toSchPseudofunctor =>
        ((η.app (.mk (op S))).toFunctor.obj
          ((j.left.app (.mk (op S))).toFunctor.obj x)).down.as) D.parameter_over).symm
    rw [D.openProjection_left]
    refine (congrArg (fun η : D.total.X.toSchPseudofunctor ⟶
      (schemeStack B).toSchPseudofunctor => ((η.app (.mk (op S))).toFunctor.obj
        ((j.left.app (.mk (op S))).toFunctor.obj x)).down.as) h1).trans (h2.trans ?_)
    refine Eq.trans ?_ (Category.assoc _ _ _)
    exact congrArg (· ≫ (𝔸(PUnit.{u + 1}; B) ↘ B))
      (congrArg (fun η : U.X.toSchPseudofunctor ⟶
        (schemeStack 𝔸(PUnit.{u + 1}; B)).toSchPseudofunctor =>
          ((η.app (.mk (op S))).toFunctor.obj x).down.as) hb).symm
  let r := G.ι ≫ (𝔸(PUnit.{u + 1}; B) ↘ B)
  let F : StackInGroupoids.Hom U.X (twoFibreProductStack Z.toBase (schemeStackMap r)) :=
    TauCeti.Stack.twoFiberProduct.lift.{u + 1, u} Z.toBase (schemeStackMap r)
      D.openProjection.left b (eqToIso hF0)
  let pY : StackInGroupoids.Hom (twoFibreProductStack Z.toBase (schemeStackMap r)) Z.X :=
    TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} Z.toBase (schemeStackMap r)
  have e1 : @Iso (U.X.toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (F.vcomp pY) D.openProjection.left :=
    TauCeti.Stack.twoFiberProduct.liftCompFst.{u + 1, u} Z.toBase (schemeStackMap r)
      D.openProjection.left b (eqToIso hF0)
  have h4 : IsTwoCartesian a (schemeStackMap g) (F.vcomp pY) p.left := by
    refine isTwoCartesian_swap (isTwoCartesian_of_iso_top_bot (eqToIso ?_) (eqToIso ?_ ≪≫ e1.symm)
      h3)
    · exact (schemeStackMap_comp_eq _ _).symm
    · exact D.openProjection_left.symm
  obtain ⟨cX, hX⟩ := h4.exists_lift_isEquivalence
  let cY : @Iso ((schemeStack (π ⁻¹ᵁ G : Scheme)).toSchPseudofunctor ⟶ Z.X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory ((a.vcomp F).vcomp pY) ((schemeStackMap g).vcomp p.left) :=
    (Bicategory.associator (B := SchPseudofunctor.{u}) a F pY) ≪≫ cX
  have hY := isEquivalence_lift_fibreProduct_chart Z.toBase r p.left T.hom (Over.w p) g β hpb
    (a.vcomp F) (fun S v => congrArg (fun η : (schemeStack (π ⁻¹ᵁ G : Scheme)).toSchPseudofunctor ⟶
      (schemeStack G.toScheme).toSchPseudofunctor =>
        ((η.app (.mk (op S))).toFunctor.obj ⟨⟨v⟩⟩).down.as) hab) cY
  have hFe : F.IsFiberwiseEquiv := (StackInGroupoids.Hom.isFiberwiseEquiv_iff F).2 fun S =>
    isEquivalence_of_common_chart Z F pY ⟨T.left, p.left, hsm, hS⟩ g a cX cY
      (fun S x => heq_of_eq (Category.id_comp _).symm) hX hY (op S)
  have hsnd : @Iso (U.X.toSchPseudofunctor ⟶ (schemeStack G.toScheme).toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory
      (F.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} Z.toBase (schemeStackMap r)))
      b :=
    TauCeti.Stack.twoFiberProduct.liftCompSnd.{u + 1, u} Z.toBase (schemeStackMap r)
      D.openProjection.left b (eqToIso hF0)
  let idG := Pseudofunctor.StrongTrans.id (schemeStack G.toScheme).toSchPseudofunctor
  have hid : StackInGroupoids.Hom.IsFiberwiseEquiv
      (X := schemeStack G.toScheme) (Y := schemeStack G.toScheme) idG :=
    StackInGroupoids.Hom.isFiberwiseEquiv_id _
  have hsq : IsTwoCartesian F b
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} Z.toBase (schemeStackMap r)) idG := by
    let e : @Iso (U.X.toSchPseudofunctor ⟶ (schemeStack G.toScheme).toSchPseudofunctor)
        Pseudofunctor.StrongTrans.homCategory
        (F.vcomp (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} Z.toBase (schemeStackMap r)))
        (b.vcomp idG) :=
      hsnd ≪≫ (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) b).symm
    refine isTwoCartesian_of_isFiberwiseEquiv hFe hid e.hom.as fun S => ?_
    exact ⟨⟨e.inv.as.app S, congrArg (fun m => m.as.app S) e.hom_inv_id,
      congrArg (fun m => m.as.app S) e.inv_hom_id⟩⟩
  have h5 := isTwoCartesian_paste_left
    (stackTwoFibreProductCartesianCell_isTwoCartesian Z.toBase (schemeStackMap r)) hsq rfl rfl
  refine isTwoCartesian_of_iso_top_bot e1 ?_ h5
  exact Bicategory.leftUnitor (B := SchPseudofunctor.{u}) _

/-- Public wrapper: a point of a stack deformation space avoids the zero fibre exactly when its
parameter lies in the part `t ≠ 0` of the affine line. -/
theorem mem_openComplement_iff_parameter_public {B : Scheme.{u}} {W Z : StackOver B}
    {w : StackOver.Hom W Z} (D : StackDeformationSpace w) (T : Scheme.{u})
    (x : D.total.X.toSchPseudofunctor.obj ⟨op T⟩) :
    (D.zero.openComplementObjects D.total.X).prop ⟨op T⟩ x ↔
      Set.range (((D.parameter.app ⟨op T⟩).toFunctor.obj x).down.as).base ⊆
        ((𝔸(PUnit.{u + 1}; B)).basicOpen (AffineSpace.coord B PUnit.unit) :
          Set (𝔸(PUnit.{u + 1}; B))) :=
  mem_openComplement_iff_parameter D T x

end HodgeAtoms.Stack
