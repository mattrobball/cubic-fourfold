module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.FunctorToTypes
public import Mathlib.CategoryTheory.Limits.Presheaf
public import Mathlib.CategoryTheory.Sites.EpiMono

/-!
# Covering-flat functors have a left-exact Yoneda extension

Let `u : C ⥤ Sheaf K (Type w)` be covering-flat: the objects `u c` jointly cover the
terminal sheaf, binary products `u c ⨯ u d` are jointly covered by the cones
`u e ⟶ u c ⨯ u d` coming from spans in `C`, and equalizers of `u f, u g` are jointly
covered by the maps `u e ⟶ equalizer (u f) (u g)` coming from equalizing arrows in `C`.
Then the pointwise left Kan extension `L = uliftYoneda.leftKanExtension u` preserves
finite limits (Stacks, Sites and Sheaves, "u_s is left exact"; Mac Lane–Moerdijk VII.9.1).

The proof is element-wise and stalk-free. Every section of `L P` is locally the image of
a generator `(c, x : P c, y : u c)`; two generators with the same image are locally joined
by a single span in `C` (a quotient-presheaf argument, using the product and equalizer
covering conditions to merge spans). From this the comparison maps for the terminal object,
binary products and equalizers are locally injective and locally surjective, hence
isomorphisms of sheaves of types.
-/

public section

open CategoryTheory Category Limits Opposite

universe w

variable {C D : Type w} [Category.{w} C] [Category.{w} D]
variable {K : GrothendieckTopology D}
variable (u : C ⥤ Sheaf K (Type w))



/-- A covering-flat (SGA4 / Stacks Tag 00XU-style filtering) functor into a sheaf
topos has a finite-limit-preserving Yoneda extension: if the objects `u(c)`
jointly cover the terminal sheaf, if every binary product in the topos is
jointly covered by cones from `u`, and if every equalizer in the topos is
jointly covered by equalizing arrows from `u`, then
`uliftYoneda.leftKanExtension u` preserves finite limits. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.yoneda_extension_finite_limits.covering_flat_implies_left_exact"]
theorem yoneda_extension_preservesFiniteLimits_of_covering_flat
    [HasTerminal (Sheaf K (Type w))]
    [HasBinaryProducts (Sheaf K (Type w))]
    [HasEqualizers (Sheaf K (Type w))]
    [HasCoproduct fun c : C => u.obj c]
    [∀ (c d : C), HasCoproduct fun p : (Σ e : C, (e ⟶ c) × (e ⟶ d)) => u.obj p.1]
    [∀ {c d : C} (f g : c ⟶ d),
      HasCoproduct fun p : (Σ e : C, { h : e ⟶ c // h ≫ f = h ≫ g }) => u.obj p.1]
    [uliftYoneda.{w}.HasLeftKanExtension u]
    (_h_cover : Epi (Sigma.desc fun c : C => terminal.from (u.obj c)))
    (_h_prod : ∀ (c d : C),
      Epi (Sigma.desc fun p : (Σ e : C, (e ⟶ c) × (e ⟶ d)) =>
        prod.lift (u.map p.2.1) (u.map p.2.2)))
    (_h_eq : ∀ {c d : C} (f g : c ⟶ d),
      Epi (Sigma.desc fun p : (Σ e : C, { h : e ⟶ c // h ≫ f = h ≫ g }) =>
        (equalizer.lift (u.map p.2.1) (by rw [← u.map_comp, ← u.map_comp, p.2.2]) :
          u.obj p.1 ⟶ equalizer (u.map f) (u.map g)))) :
    PreservesFiniteLimits (uliftYoneda.{w}.leftKanExtension u) := by
  set L := uliftYoneda.{w}.leftKanExtension u
  let gen (P : Cᵒᵖ ⥤ Type w) (c : C) (x : P.obj (op c)) : u.obj c ⟶ L.obj P :=
    NatTrans.app (Functor.leftKanExtensionUnit (uliftYoneda : _ ⥤ (_ ⥤ Type _)) u) c ≫
      CategoryTheory.Functor.map (Functor.leftKanExtension (uliftYoneda : _ ⥤ (_ ⥤ Type _)) u)
        (Equiv.symm (uliftYonedaEquiv (F := P)) x)
  have colimit_locally_generated := fun {J : Type w} [SmallCategory J] (G : J ⥤ Sheaf K (Type w))
    {c : Cocone G} (hc : IsColimit c) (d : D) (s : c.pt.obj.obj (op d))  => (show ∃ S ∈ K d, ∀ ⦃d' : D⦄ (f : d' ⟶ d), S f → ∃ (j : J) (y : (G.obj j).obj.obj (op d')),
      c.pt.obj.map f.op s = (c.ι.app j).hom.app (op d') y from by
      let E := colimit.cocone (G ⋙ sheafToPresheaf K (Type w))
      let hE := colimit.isColimit (G ⋙ sheafToPresheaf K (Type w))
      let e := (Sheaf.isColimitSheafifyCocone E hE).coconePointUniqueUpToIso hc
      let t := e.inv.hom.app (op d) s
      refine ⟨_, Presheaf.imageSieve_mem K (toSheafify K E.pt) t, fun d' f hf => ?_⟩
      obtain ⟨t', ht'⟩ := hf
      obtain ⟨j, y, rfl⟩ := FunctorToTypes.jointly_surjective _ (op d') hE t'
      refine ⟨j, y, ?_⟩
      have h1 : s = e.hom.hom.app (op d) t := by
        simp only [t]
        rw [← types_comp_apply (e.inv.hom.app _) (e.hom.hom.app _), ← NatTrans.comp_app,
          ← ObjectProperty.FullSubcategory.comp_hom, e.inv_hom_id]
        rfl
      have h2 := (Sheaf.isColimitSheafifyCocone E hE).comp_coconePointUniqueUpToIso_hom hc j
      rw [h1, ← NatTrans.naturality_apply,
        show (Sheaf.sheafifyCocone E).pt.obj.map f.op t = _ from ht'.symm,
        ← h2, ObjectProperty.FullSubcategory.comp_hom,
        NatTrans.comp_app, types_comp_apply, Sheaf.sheafifyCocone_ι_app_val]
      rfl

  )
  have local_trans := fun {d : D} {S : Sieve d} (hS : S ∈ K d) {Pr : ∀ ⦃d' : D⦄, (d' ⟶ d) → Prop}
    (h : ∀ ⦃d' : D⦄ (f : d' ⟶ d), S f →
      ∃ T ∈ K d', ∀ ⦃d'' : D⦄ (g : d'' ⟶ d'), T g → Pr (g ≫ f))  => (show ∃ S' ∈ K d, ∀ ⦃d' : D⦄ (f : d' ⟶ d), S' f → Pr f from by
      choose T hT hPr using h
      refine ⟨Sieve.bind S.arrows (fun _ f hf => T f hf), K.bind_covering hS (fun _ f hf => hT f hf),
        ?_⟩
      rintro d' _ ⟨d'', g, f, hf, hg, rfl⟩
      exact hPr f hf g hg

  )
  have epi_sigma_locally := fun {I : Type w} {X : I → Sheaf K (Type w)} [HasCoproduct X]
    {Y : Sheaf K (Type w)} (fam : ∀ i, X i ⟶ Y) [Epi (Sigma.desc fam)] {d : D}
    (s : Y.obj.obj (op d))  => (show ∃ S ∈ K d, ∀ ⦃d' : D⦄ (f : d' ⟶ d), S f → ∃ (i : I) (z : (X i).obj.obj (op d')),
      Y.obj.map f.op s = (fam i).hom.app (op d') z from by
      have := (Sheaf.isLocallySurjective_iff_epi (Sigma.desc fam)).2 inferInstance
      refine local_trans (Presheaf.imageSieve_mem K (Sigma.desc fam).hom s) ?_
      rintro d' f ⟨t, ht⟩
      obtain ⟨T, hT, H⟩ := colimit_locally_generated _ (colimit.isColimit (Discrete.functor X)) d' t
      refine ⟨T, hT, fun d'' g hg => ?_⟩
      obtain ⟨⟨i⟩, z, hz⟩ := H g hg
      refine ⟨i, z, ?_⟩
      rw [op_comp, Functor.map_comp, types_comp_apply, ← ht, ← NatTrans.naturality_apply]
      change (Sigma.desc fam).hom.app (op d'') ((∐ X).obj.map g.op t) = _
      rw [show (∐ X).obj.map g.op t = _ from hz]
      have key : colimit.ι (Discrete.functor X) ⟨i⟩ ≫ Sigma.desc fam = fam i := colimit.ι_desc _ _
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (fun φ => φ.hom) key) (op d'')) z

  )
  have prod_section := fun {X Y : Sheaf K (Type w)} [HasBinaryProduct X Y] {d : D}
    (a : X.obj.obj (op d)) (b : Y.obj.obj (op d))  => (show ∃ t : (X ⨯ Y).obj.obj (op d), (prod.fst : X ⨯ Y ⟶ X).hom.app _ t = a ∧
      (prod.snd : X ⨯ Y ⟶ Y).hom.app _ t = b from by
      let F := sheafToPresheaf K (Type w) ⋙ (evaluation _ _).obj (op d)
      let e := PreservesLimitPair.iso F X Y
      let l : PUnit.{w+1} ⟶ F.obj X ⨯ F.obj Y :=
        prod.lift (TypeCat.ofHom fun _ => a) (TypeCat.ofHom fun _ => b)
      refine ⟨e.inv (l PUnit.unit), ?_, ?_⟩
      · have h := ConcreteCategory.congr_hom (PreservesLimitPair.iso_inv_fst F X Y) (l PUnit.unit)
        refine h.trans ?_
        change (l ≫ prod.fst) PUnit.unit = a
        simp [l]
      · have h := ConcreteCategory.congr_hom (PreservesLimitPair.iso_inv_snd F X Y) (l PUnit.unit)
        refine h.trans ?_
        change (l ≫ prod.snd) PUnit.unit = b
        simp [l]

  )
  have equalizer_section := fun {X Y : Sheaf K (Type w)} (f g : X ⟶ Y) [HasEqualizer f g] {d : D}
    (a : X.obj.obj (op d)) (ha : f.hom.app _ a = g.hom.app _ a)  => (show ∃ t : (equalizer f g).obj.obj (op d), (equalizer.ι f g).hom.app _ t = a from by
      let F := sheafToPresheaf K (Type w) ⋙ (evaluation _ _).obj (op d)
      let e := PreservesEqualizer.iso F f g
      have hw : (TypeCat.ofHom fun _ : PUnit.{w+1} => a) ≫ F.map f =
          (TypeCat.ofHom fun _ : PUnit.{w+1} => a) ≫ F.map g := by
        ext
        exact ha
      let l : PUnit.{w+1} ⟶ equalizer (F.map f) (F.map g) := equalizer.lift _ hw
      refine ⟨e.inv (l PUnit.unit), ?_⟩
      have h := ConcreteCategory.congr_hom (PreservesEqualizer.iso_inv_ι F f g) (l PUnit.unit)
      refine h.trans ?_
      change (l ≫ equalizer.ι _ _) PUnit.unit = a
      simp [l]

  )
  have app_eq := fun {X Y : Sheaf K (Type w)} {φ ψ : X ⟶ Y} (h : φ = ψ) (U : Dᵒᵖ)
    (x : X.obj.obj U)  => (show φ.hom.app U x = ψ.hom.app U x from by
     rw [h]

  )
  have comp_app' := fun {X Y Z : Sheaf K (Type w)} (φ : X ⟶ Y) (ψ : Y ⟶ Z) (U : Dᵒᵖ)
    (x : X.obj.obj U)  => (show (φ ≫ ψ).hom.app U x = ψ.hom.app U (φ.hom.app U x) from rfl)
  have restr_comp := fun (X : Sheaf K (Type w)) {d d' d'' : D} (f : d' ⟶ d) (g : d'' ⟶ d')
    (x : X.obj.obj (op d))  => (show X.obj.map (g ≫ f).op x = X.obj.map g.op (X.obj.map f.op x) from by
      rw [op_comp, Functor.map_comp]; rfl



  )
  have merge := fun
    (h_prod : ∀ (c d : C),
      Epi (Sigma.desc fun p : (Σ e : C, (e ⟶ c) × (e ⟶ d)) =>
        prod.lift (u.map p.2.1) (u.map p.2.2)))
    (h_eq : ∀ {c d : C} (f g : c ⟶ d),
      Epi (Sigma.desc fun p : (Σ e : C, { h : e ⟶ c // h ≫ f = h ≫ g }) =>
        (equalizer.lift (u.map p.2.1) (by rw [← u.map_comp, ← u.map_comp, p.2.2]) :
          u.obj p.1 ⟶ equalizer (u.map f) (u.map g))))
    {c e1 e2 : C} (a1 : e1 ⟶ c) (a2 : e2 ⟶ c) {d : D} (z1 : (u.obj e1).obj.obj (op d))
    (z2 : (u.obj e2).obj.obj (op d))
    (hz : (u.map a1).hom.app _ z1 = (u.map a2).hom.app _ z2)  => (show ∃ S ∈ K d, ∀ ⦃d' : D⦄ (f : d' ⟶ d), S f → ∃ (e : C) (k1 : e ⟶ e1) (k2 : e ⟶ e2)
      (z : (u.obj e).obj.obj (op d')), k1 ≫ a1 = k2 ≫ a2 ∧
        (u.map k1).hom.app _ z = (u.obj e1).obj.map f.op z1 ∧
        (u.map k2).hom.app _ z = (u.obj e2).obj.map f.op z2 from by
      obtain ⟨t, ht1, ht2⟩ := prod_section z1 z2
      have := h_prod e1 e2
      obtain ⟨S, hS, H⟩ := epi_sigma_locally (fun p : (Σ e : C, (e ⟶ e1) × (e ⟶ e2)) =>
        prod.lift (u.map p.2.1) (u.map p.2.2)) t
      refine local_trans hS ?_
      intro d' f hf
      obtain ⟨⟨e, k1, k2⟩, z, hz'⟩ := H f hf
      have hk1 : (u.map k1).hom.app _ z = (u.obj e1).obj.map f.op z1 := by
        have := congrArg ((prod.fst : u.obj e1 ⨯ u.obj e2 ⟶ _).hom.app (op d')) hz'
        rw [NatTrans.naturality_apply, ht1] at this
        rw [this, ← comp_app']
        exact (app_eq (prod.lift_fst _ _) _ _).symm
      have hk2 : (u.map k2).hom.app _ z = (u.obj e2).obj.map f.op z2 := by
        have := congrArg ((prod.snd : u.obj e1 ⨯ u.obj e2 ⟶ _).hom.app (op d')) hz'
        rw [NatTrans.naturality_apply, ht2] at this
        rw [this, ← comp_app']
        exact (app_eq (prod.lift_snd _ _) _ _).symm
      have heq : (u.map (k1 ≫ a1)).hom.app _ z = (u.map (k2 ≫ a2)).hom.app _ z := by
        rw [u.map_comp, u.map_comp, comp_app', comp_app', hk1, hk2, NatTrans.naturality_apply,
          NatTrans.naturality_apply, hz]
      obtain ⟨t', ht'⟩ := equalizer_section (u.map (k1 ≫ a1)) (u.map (k2 ≫ a2)) z heq
      have := h_eq (k1 ≫ a1) (k2 ≫ a2)
      obtain ⟨T, hT, H'⟩ := epi_sigma_locally
        (fun p : (Σ e'' : C, { h : e'' ⟶ e // h ≫ (k1 ≫ a1) = h ≫ (k2 ≫ a2) }) =>
          (equalizer.lift (u.map p.2.1) (by rw [← u.map_comp, ← u.map_comp, p.2.2]) :
            u.obj p.1 ⟶ equalizer (u.map (k1 ≫ a1)) (u.map (k2 ≫ a2)))) t'
      refine ⟨T, hT, fun d'' g hg => ?_⟩
      obtain ⟨⟨e', h, hh⟩, z', hz''⟩ := H' g hg
      have hzz : (u.map h).hom.app _ z' = (u.obj e).obj.map g.op z := by
        have := congrArg ((equalizer.ι (u.map (k1 ≫ a1)) (u.map (k2 ≫ a2))).hom.app (op d'')) hz''
        rw [NatTrans.naturality_apply, ht'] at this
        rw [this, ← comp_app']
        exact (app_eq (equalizer.lift_ι _ _) _ _).symm
      refine ⟨e', h ≫ k1, h ≫ k2, z', by simpa only [assoc] using hh, ?_, ?_⟩
      · rw [u.map_comp, comp_app', hzz, NatTrans.naturality_apply, hk1, restr_comp]
      · rw [u.map_comp, comp_app', hzz, NatTrans.naturality_apply, hk2, restr_comp]




  )
  have quot_criterion := fun (P : Cᵒᵖ ⥤ Type w)
    (r : ∀ d : D, (Σ c : C, P.obj (op c) × (u.obj c).obj.obj (op d)) →
      (Σ c : C, P.obj (op c) × (u.obj c).obj.obj (op d)) → Prop)
    (hr : ∀ d, Equivalence (r d))
    (hres : ∀ {d d' : D} (f : d' ⟶ d) (a b : Σ c : C, P.obj (op c) × (u.obj c).obj.obj (op d)),
      r d a b → r d' ⟨a.1, a.2.1, (u.obj a.1).obj.map f.op a.2.2⟩
        ⟨b.1, b.2.1, (u.obj b.1).obj.map f.op b.2.2⟩)
    (hloc : ∀ (d : D) (a b : Σ c : C, P.obj (op c) × (u.obj c).obj.obj (op d)),
      ∀ S ∈ K d, (∀ ⦃d' : D⦄ (f : d' ⟶ d), S f → r d' ⟨a.1, a.2.1, (u.obj a.1).obj.map f.op a.2.2⟩
        ⟨b.1, b.2.1, (u.obj b.1).obj.map f.op b.2.2⟩) → r d a b)
    (hgen : ∀ (d : D) {c c' : C} (g : c ⟶ c') (x' : P.obj (op c'))
      (y : (u.obj c).obj.obj (op d)), r d ⟨c, P.map g.op x', y⟩ ⟨c', x', (u.map g).hom.app _ y⟩)
    {d : D} {c c' : C} (x : P.obj (op c)) (x' : P.obj (op c'))
    (y : (u.obj c).obj.obj (op d)) (y' : (u.obj c').obj.obj (op d))
    (h : (gen P c x).hom.app (op d) y = (gen P c' x').hom.app (op d) y')  => (show r d ⟨c, x, y⟩ ⟨c', x', y'⟩ from by
      let S : ∀ d : D, Setoid (Σ c : C, P.obj (op c) × (u.obj c).obj.obj (op d)) :=
        fun d => ⟨r d, hr d⟩
      let Q : Dᵒᵖ ⥤ Type w :=
        { obj := fun U => _root_.Quotient (S U.unop)
          map := fun {U V} f => TypeCat.ofHom (Quotient.map'
            (fun a => ⟨a.1, a.2.1, (u.obj a.1).obj.map f a.2.2⟩)
            (fun a b hab => hres f.unop a b hab))
          map_id := fun U => by
            ext q
            obtain ⟨⟨c, x, y⟩⟩ := q
            change (Quotient.mk _ ⟨c, x, (u.obj c).obj.map (𝟙 U) y⟩ : _root_.Quotient (S U.unop)) =
              Quotient.mk _ ⟨c, x, y⟩
            rw [Functor.map_id_apply]
          map_comp := fun {U V W} f g => by
            ext q
            obtain ⟨⟨c, x, y⟩⟩ := q
            change (Quotient.mk _ ⟨c, x, (u.obj c).obj.map (f ≫ g) y⟩ : _root_.Quotient (S W.unop)) =
              Quotient.mk _ ⟨c, x, (u.obj c).obj.map g ((u.obj c).obj.map f y)⟩
            rw [Functor.map_comp_apply] }
      let ψ : ∀ (c : C) (x : P.obj (op c)), (u.obj c).obj ⟶ Q := fun c x =>
        { app := fun U => TypeCat.ofHom fun y => (Quotient.mk (S U.unop) ⟨c, x, y⟩ : _root_.Quotient _)
          naturality := fun U V f => by ext y; rfl }
      let cocone : Cocone (CostructuredArrow.proj uliftYoneda.{w} P ⋙ u) :=
        { pt := (presheafToSheaf K (Type w)).obj Q
          ι :=
            { app := fun j => ⟨ψ j.left (uliftYonedaEquiv.{w} j.hom) ≫ toSheafify K Q⟩
              naturality := fun j j' m => by
                ext U y
                have hx : P.map m.left.op (uliftYonedaEquiv.{w} j'.hom) =
                    uliftYonedaEquiv.{w} j.hom := by
                  rw [uliftYonedaEquiv_naturality]
                  congr 1
                  exact CostructuredArrow.w m
                have hg := hgen (unop U) m.left (uliftYonedaEquiv.{w} j'.hom) y
                rw [hx] at hg
                change (toSheafify K Q).app U (Quotient.mk _ ⟨j'.left, _, (u.map m.left).hom.app U y⟩) =
                  (toSheafify K Q).app U (Quotient.mk _ ⟨j.left, _, y⟩)
                congr 1
                exact Quotient.sound ((hr _).symm hg) } }
      have hL := (uliftYoneda.{w}.isPointwiseLeftKanExtensionLeftKanExtensionUnit u) P
      have key : ∀ (c : C) (x : P.obj (op c)) (y : (u.obj c).obj.obj (op d)),
          (hL.desc cocone).hom.app (op d) ((gen P c x).hom.app (op d) y) =
            (toSheafify K Q).app (op d) (Quotient.mk _ ⟨c, x, y⟩) := by
        intro c x y
        have := app_eq (hL.fac cocone (CostructuredArrow.mk (uliftYonedaEquiv.{w}.symm x))) (op d) y
        refine this.trans ?_
        change (toSheafify K Q).app (op d)
          (Quotient.mk _ ⟨c, uliftYonedaEquiv.{w} (uliftYonedaEquiv.{w}.symm x), y⟩) = _
        rw [Equiv.apply_symm_apply]
      have h2 := congrArg ((hL.desc cocone).hom.app (op d)) h
      rw [key, key] at h2
      have hmem := Presheaf.equalizerSieve_mem K (toSheafify K Q) _ _ h2
      exact hloc d ⟨c, x, y⟩ ⟨c', x', y'⟩ _ hmem (fun d' f hf => Quotient.exact hf)

  )
  have map_id_app := fun (c : C) (U : Dᵒᵖ) (z : (u.obj c).obj.obj U)  => (show (u.map (𝟙 c)).hom.app U z = z from by
      rw [u.map_id]; rfl


  )
  have local_span := fun
    (h_prod : ∀ (c d : C),
      Epi (Sigma.desc fun p : (Σ e : C, (e ⟶ c) × (e ⟶ d)) =>
        prod.lift (u.map p.2.1) (u.map p.2.2)))
    (h_eq : ∀ {c d : C} (f g : c ⟶ d),
      Epi (Sigma.desc fun p : (Σ e : C, { h : e ⟶ c // h ≫ f = h ≫ g }) =>
        (equalizer.lift (u.map p.2.1) (by rw [← u.map_comp, ← u.map_comp, p.2.2]) :
          u.obj p.1 ⟶ equalizer (u.map f) (u.map g))))
    (P : Cᵒᵖ ⥤ Type w) {d : D} {c c' : C} (x : P.obj (op c)) (x' : P.obj (op c'))
    (y : (u.obj c).obj.obj (op d)) (y' : (u.obj c').obj.obj (op d))
    (h : (gen P c x).hom.app (op d) y = (gen P c' x').hom.app (op d) y')  => (show ∃ S ∈ K d, ∀ ⦃d' : D⦄ (f : d' ⟶ d), S f →
      ∃ (e : C) (g : e ⟶ c) (g' : e ⟶ c') (z : (u.obj e).obj.obj (op d')),
        P.map g.op x = P.map g'.op x' ∧
        (u.map g).hom.app (op d') z = (u.obj c).obj.map f.op y ∧
        (u.map g').hom.app (op d') z = (u.obj c').obj.map f.op y' from by
      refine quot_criterion P (fun d a b => ∃ S ∈ K d, ∀ ⦃d' : D⦄ (f : d' ⟶ d), S f →
          ∃ (e : C) (g : e ⟶ a.1) (g' : e ⟶ b.1) (z : (u.obj e).obj.obj (op d')),
            P.map g.op a.2.1 = P.map g'.op b.2.1 ∧
            (u.map g).hom.app (op d') z = (u.obj a.1).obj.map f.op a.2.2 ∧
            (u.map g').hom.app (op d') z = (u.obj b.1).obj.map f.op b.2.2)
        (fun d => ⟨?_, ?_, ?_⟩) ?_ ?_ ?_ x x' y y' h
      · rintro ⟨c, x, y⟩
        exact ⟨⊤, K.top_mem _, fun d' f _ => ⟨c, 𝟙 c, 𝟙 c, (u.obj c).obj.map f.op y, rfl,
          map_id_app _ _ _, map_id_app _ _ _⟩⟩
      · rintro a b ⟨S, hS, H⟩
        refine ⟨S, hS, fun d' f hf => ?_⟩
        obtain ⟨e, g, g', z, h1, h2, h3⟩ := H f hf
        exact ⟨e, g', g, z, h1.symm, h3, h2⟩
      · rintro a b c3 ⟨S1, hS1, H1⟩ ⟨S2, hS2, H2⟩
        refine local_trans (K.intersection_covering hS1 hS2) ?_
        rintro d' f ⟨hf1, hf2⟩
        obtain ⟨e1, g1, g1', z1, hx1, hy1, hy1'⟩ := H1 f hf1
        obtain ⟨e2, g2, g2', z2, hx2, hy2, hy2'⟩ := H2 f hf2
        obtain ⟨T, hT, HT⟩ := merge h_prod h_eq g1' g2 z1 z2 (hy1'.trans hy2.symm)
        refine ⟨T, hT, fun d'' k hk => ?_⟩
        obtain ⟨e, k1, k2, z, hk12, hz1, hz2⟩ := HT k hk
        refine ⟨e, k1 ≫ g1, k2 ≫ g2', z, ?_, ?_, ?_⟩
        · rw [op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hx1, ← hx2,
            ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hk12]
        · rw [u.map_comp, comp_app', hz1, NatTrans.naturality_apply, hy1, restr_comp]
        · rw [u.map_comp, comp_app', hz2, NatTrans.naturality_apply, hy2', restr_comp]
      · rintro d d' f a b ⟨S, hS, H⟩
        refine ⟨S.pullback f, K.pullback_stable f hS, fun d'' g hg => ?_⟩
        obtain ⟨e, g1, g1', z, h1, h2, h3⟩ := H (g ≫ f) hg
        exact ⟨e, g1, g1', z, h1, h2.trans (restr_comp _ _ _ _), h3.trans (restr_comp _ _ _ _)⟩
      · intro d a b S hS H
        refine local_trans hS (fun d' f hf => ?_)
        obtain ⟨T, hT, HT⟩ := H f hf
        refine ⟨T, hT, fun d'' g hg => ?_⟩
        obtain ⟨e, g1, g1', z, h1, h2, h3⟩ := HT g hg
        exact ⟨e, g1, g1', z, h1, h2.trans (restr_comp _ _ _ _).symm,
          h3.trans (restr_comp _ _ _ _).symm⟩
      · intro d c c' g x' y
        refine ⟨⊤, K.top_mem _, fun d' f _ => ⟨c, 𝟙 c, g, (u.obj c).obj.map f.op y, ?_,
          map_id_app _ _ _, NatTrans.naturality_apply _ _ _⟩⟩
        rw [op_id, Functor.map_id_apply]

  )
  have ι_naturality := fun (P : Cᵒᵖ ⥤ Type w) {c c' : C} (g : c ⟶ c') (x' : P.obj (op c'))  => (show gen P c (P.map g.op x') = u.map g ≫ gen P c' x' from by
      dsimp [gen]
      erw [uliftYonedaEquiv_symm_map]
      rw [Functor.map_comp, ← assoc, ← assoc (u.map g)]
      congr 1
      exact ((uliftYoneda.{w}.leftKanExtensionUnit u).naturality g).symm

  )
  have ι_comp_map := fun {P Q : Cᵒᵖ ⥤ Type w} (α : P ⟶ Q) (c : C) (x : P.obj (op c))  => (show gen P c x ≫ (uliftYoneda.{w}.leftKanExtension u).map α = gen Q c (α.app _ x) from by
      dsimp [gen]
      simp only [assoc, ← Functor.map_comp]
      erw [uliftYonedaEquiv_symm_comp]


  )
  have iso_of_local := fun {X Y : Sheaf K (Type w)} (φ : X ⟶ Y)
    (hinj : ∀ (d : D) (t1 t2 : X.obj.obj (op d)), φ.hom.app _ t1 = φ.hom.app _ t2 →
      ∃ S ∈ K d, ∀ ⦃d' : D⦄ (f : d' ⟶ d), S f → X.obj.map f.op t1 = X.obj.map f.op t2)
    (hsurj : ∀ (d : D) (s : Y.obj.obj (op d)), ∃ S ∈ K d, ∀ ⦃d' : D⦄ (f : d' ⟶ d), S f →
      ∃ t, φ.hom.app _ t = Y.obj.map f.op s)  => (show IsIso φ from by
      have : Sheaf.IsLocallyInjective φ := ⟨fun {U} x y h => by
        obtain ⟨S, hS, H⟩ := hinj U.unop x y h
        exact K.superset_covering (fun d' f hf => H f hf) hS⟩
      have : Sheaf.IsLocallySurjective φ := ⟨fun {U} s => by
        obtain ⟨S, hS, H⟩ := hsurj U s
        exact K.superset_covering (fun d' f hf => H f hf) hS⟩
      exact (Sheaf.isLocallyBijective_iff_isIso φ).1 ⟨inferInstance, inferInstance⟩

  )
  have prod_ext := fun {X Y : Sheaf K (Type w)} [HasBinaryProduct X Y] {d : D}
    (a b : (X ⨯ Y).obj.obj (op d))
    (h1 : (prod.fst : X ⨯ Y ⟶ X).hom.app _ a = (prod.fst : X ⨯ Y ⟶ X).hom.app _ b)
    (h2 : (prod.snd : X ⨯ Y ⟶ Y).hom.app _ a = (prod.snd : X ⨯ Y ⟶ Y).hom.app _ b)  => (show a = b from by
      let F := sheafToPresheaf K (Type w) ⋙ (evaluation _ _).obj (op d)
      have hl := isLimitOfPreserves F (limit.isLimit (pair X Y))
      have := hl.hom_ext (f := TypeCat.ofHom fun _ : PUnit.{w+1} => a)
        (f' := TypeCat.ofHom fun _ : PUnit.{w+1} => b) (by
          rintro ⟨⟨⟩⟩
          · ext; exact h1
          · ext; exact h2)
      exact ConcreteCategory.congr_hom this PUnit.unit

  )
  have equalizer_ext := fun {X Y : Sheaf K (Type w)} {f g : X ⟶ Y} [HasEqualizer f g] {d : D}
    (a b : (equalizer f g).obj.obj (op d))
    (h : (equalizer.ι f g).hom.app _ a = (equalizer.ι f g).hom.app _ b)  => (show a = b from by
      let F := sheafToPresheaf K (Type w) ⋙ (evaluation _ _).obj (op d)
      have hl := isLimitOfPreserves F (limit.isLimit (parallelPair f g))
      have := hl.hom_ext (f := TypeCat.ofHom fun _ : PUnit.{w+1} => a)
        (f' := TypeCat.ofHom fun _ : PUnit.{w+1} => b) (by
          rintro (_ | _)
          · ext; exact h
          · ext
            change F.map (limit.π (parallelPair f g) WalkingParallelPair.one) a =
              F.map (limit.π (parallelPair f g) WalkingParallelPair.one) b
            rw [← limit.w (parallelPair f g) WalkingParallelPairHom.left, F.map_comp]
            exact congrArg (F.map f) h)
      exact ConcreteCategory.congr_hom this PUnit.unit



  )
  have pair_locally := fun
    (h_prod : ∀ (c d : C),
      Epi (Sigma.desc fun p : (Σ e : C, (e ⟶ c) × (e ⟶ d)) =>
        prod.lift (u.map p.2.1) (u.map p.2.2)))
    {e1 e2 : C} {d : D} (z1 : (u.obj e1).obj.obj (op d)) (z2 : (u.obj e2).obj.obj (op d))  => (show ∃ S ∈ K d, ∀ ⦃d' : D⦄ (f : d' ⟶ d), S f → ∃ (e : C) (k1 : e ⟶ e1) (k2 : e ⟶ e2)
      (z : (u.obj e).obj.obj (op d')),
        (u.map k1).hom.app _ z = (u.obj e1).obj.map f.op z1 ∧
        (u.map k2).hom.app _ z = (u.obj e2).obj.map f.op z2 from by
      obtain ⟨t, ht1, ht2⟩ := prod_section z1 z2
      have := h_prod e1 e2
      obtain ⟨S, hS, H⟩ := epi_sigma_locally (fun p : (Σ e : C, (e ⟶ e1) × (e ⟶ e2)) =>
        prod.lift (u.map p.2.1) (u.map p.2.2)) t
      refine ⟨S, hS, fun d' f hf => ?_⟩
      obtain ⟨⟨e, k1, k2⟩, z, hz'⟩ := H f hf
      refine ⟨e, k1, k2, z, ?_, ?_⟩
      · have := congrArg ((prod.fst : u.obj e1 ⨯ u.obj e2 ⟶ _).hom.app (op d')) hz'
        rw [NatTrans.naturality_apply, ht1] at this
        rw [this, ← comp_app']
        exact (app_eq (prod.lift_fst _ _) _ _).symm
      · have := congrArg ((prod.snd : u.obj e1 ⨯ u.obj e2 ⟶ _).hom.app (op d')) hz'
        rw [NatTrans.naturality_apply, ht2] at this
        rw [this, ← comp_app']
        exact (app_eq (prod.lift_snd _ _) _ _).symm

  )
  have equalize_locally := fun
    (h_eq : ∀ {c d : C} (f g : c ⟶ d),
      Epi (Sigma.desc fun p : (Σ e : C, { h : e ⟶ c // h ≫ f = h ≫ g }) =>
        (equalizer.lift (u.map p.2.1) (by rw [← u.map_comp, ← u.map_comp, p.2.2]) :
          u.obj p.1 ⟶ equalizer (u.map f) (u.map g))))
    {e c : C} (a1 a2 : e ⟶ c) {d : D} (z : (u.obj e).obj.obj (op d))
    (hz : (u.map a1).hom.app _ z = (u.map a2).hom.app _ z)  => (show ∃ S ∈ K d, ∀ ⦃d' : D⦄ (f : d' ⟶ d), S f → ∃ (e' : C) (m : e' ⟶ e)
      (z' : (u.obj e').obj.obj (op d')), m ≫ a1 = m ≫ a2 ∧
        (u.map m).hom.app _ z' = (u.obj e).obj.map f.op z from by
      obtain ⟨t', ht'⟩ := equalizer_section (u.map a1) (u.map a2) z hz
      have := h_eq a1 a2
      obtain ⟨T, hT, H'⟩ := epi_sigma_locally
        (fun p : (Σ e'' : C, { h : e'' ⟶ e // h ≫ a1 = h ≫ a2 }) =>
          (equalizer.lift (u.map p.2.1) (by rw [← u.map_comp, ← u.map_comp, p.2.2]) :
            u.obj p.1 ⟶ equalizer (u.map a1) (u.map a2))) t'
      refine ⟨T, hT, fun d'' g hg => ?_⟩
      obtain ⟨⟨e', h, hh⟩, z', hz''⟩ := H' g hg
      refine ⟨e', h, z', hh, ?_⟩
      have := congrArg ((equalizer.ι (u.map a1) (u.map a2)).hom.app (op d'')) hz''
      rw [NatTrans.naturality_apply, ht'] at this
      rw [this, ← comp_app']
      exact (app_eq (equalizer.lift_ι _ _) _ _).symm




  )
  have peq_mk := fun {P Q : Cᵒᵖ ⥤ Type w} (α β : P ⟶ Q) {c : C} (x : P.obj (op c))
    (hx : α.app _ x = β.app _ x)  => (show ∃ w' : (equalizer α β).obj (op c), (equalizer.ι α β).app _ w' = x from by
      have hm : uliftYonedaEquiv.{w}.symm x ≫ α = uliftYonedaEquiv.{w}.symm x ≫ β := by
        erw [uliftYonedaEquiv_symm_comp, uliftYonedaEquiv_symm_comp, hx]
      refine ⟨uliftYonedaEquiv.{w} (equalizer.lift _ hm), ?_⟩
      erw [← uliftYonedaEquiv_comp, equalizer.lift_ι, Equiv.apply_symm_apply]

  )
  have peq_inj := fun {P Q : Cᵒᵖ ⥤ Type w} (α β : P ⟶ Q) {c : C}
    {w1 w2 : (equalizer α β).obj (op c)}
    (h : (equalizer.ι α β).app _ w1 = (equalizer.ι α β).app _ w2)  => (show w1 = w2 from (mono_iff_injective ((equalizer.ι α β).app (op c))).1 inferInstance h)
  have pprod_mk := fun {P Q : Cᵒᵖ ⥤ Type w} {c : C} (a : P.obj (op c)) (b : Q.obj (op c))  => (show ∃ w' : (P ⨯ Q).obj (op c), (prod.fst : P ⨯ Q ⟶ P).app _ w' = a ∧
      (prod.snd : P ⨯ Q ⟶ Q).app _ w' = b from by
      refine ⟨uliftYonedaEquiv.{w} (prod.lift (uliftYonedaEquiv.{w}.symm a)
        (uliftYonedaEquiv.{w}.symm b)), ?_, ?_⟩
      · erw [← uliftYonedaEquiv_comp, prod.lift_fst, Equiv.apply_symm_apply]
      · erw [← uliftYonedaEquiv_comp, prod.lift_snd, Equiv.apply_symm_apply]

  )
  have pprod_ext := fun {P Q : Cᵒᵖ ⥤ Type w} {c : C} (w1 w2 : (P ⨯ Q).obj (op c))
    (h1 : (prod.fst : P ⨯ Q ⟶ P).app _ w1 = (prod.fst : P ⨯ Q ⟶ P).app _ w2)
    (h2 : (prod.snd : P ⨯ Q ⟶ Q).app _ w1 = (prod.snd : P ⨯ Q ⟶ Q).app _ w2)  => (show w1 = w2 from by
      apply uliftYonedaEquiv.{w}.symm.injective
      apply prod.hom_ext
      · erw [uliftYonedaEquiv_symm_comp, uliftYonedaEquiv_symm_comp, h1]
      · erw [uliftYonedaEquiv_symm_comp, uliftYonedaEquiv_symm_comp, h2]

  )
  have pterm_eq := fun {c : C} (a b : (⊤_ (Cᵒᵖ ⥤ Type w)).obj (op c))  => (show a = b from by
      rw [← uliftYonedaEquiv.{w}.apply_symm_apply a, ← uliftYonedaEquiv.{w}.apply_symm_apply b]
      congr 1
      exact terminal.hom_ext _ _


  )
  have sterm_eq := fun [HasTerminal (Sheaf K (Type w))] {d : D}
    (a b : (⊤_ (Sheaf K (Type w))).obj.obj (op d))  => (show a = b from by
      let F := sheafToPresheaf K (Type w) ⋙ (evaluation _ _).obj (op d)
      have hl := isLimitOfPreserves F (limit.isLimit (Functor.empty (Sheaf K (Type w))))
      have := hl.hom_ext (f := TypeCat.ofHom fun _ : PUnit.{w+1} => a)
        (f' := TypeCat.ofHom fun _ : PUnit.{w+1} => b) (fun ⟨j⟩ => j.elim)
      exact ConcreteCategory.congr_hom this PUnit.unit



  )
  have locally_generated := fun (P : Cᵒᵖ ⥤ Type w) (d : D)
    (s : ((uliftYoneda.{w}.leftKanExtension u).obj P).obj.obj (op d))  => (show ∃ S ∈ K d, ∀ ⦃d' : D⦄ (f : d' ⟶ d), S f →
      ∃ (c : C) (x : P.obj (op c)) (y : (u.obj c).obj.obj (op d')),
        ((uliftYoneda.{w}.leftKanExtension u).obj P).obj.map f.op s =
          (gen P c x).hom.app (op d') y from by
      have hL := (uliftYoneda.{w}.isPointwiseLeftKanExtensionLeftKanExtensionUnit u) P
      obtain ⟨S, hS, H⟩ := colimit_locally_generated _ hL d s
      refine ⟨S, hS, fun d' f hf => ?_⟩
      obtain ⟨j, y, hy⟩ := H f hf
      refine ⟨j.left, uliftYonedaEquiv.{w} j.hom, y, hy.trans ?_⟩
      simp only [Functor.LeftExtension.coconeAt]
      dsimp [gen]
      rw [Equiv.symm_apply_apply]


  )
  have isIso_equalizerComparison := fun
    (h_prod : ∀ (c d : C),
      Epi (Sigma.desc fun p : (Σ e : C, (e ⟶ c) × (e ⟶ d)) =>
        prod.lift (u.map p.2.1) (u.map p.2.2)))
    (h_eq : ∀ {c d : C} (f g : c ⟶ d),
      Epi (Sigma.desc fun p : (Σ e : C, { h : e ⟶ c // h ≫ f = h ≫ g }) =>
        (equalizer.lift (u.map p.2.1) (by rw [← u.map_comp, ← u.map_comp, p.2.2]) :
          u.obj p.1 ⟶ equalizer (u.map f) (u.map g))))
    {P Q : Cᵒᵖ ⥤ Type w} (α β : P ⟶ Q)  => (show IsIso (equalizerComparison α β (uliftYoneda.{w}.leftKanExtension u)) from by
      set L := uliftYoneda.{w}.leftKanExtension u
      apply iso_of_local
      · intro d t1 t2 h
        have hP : (L.map (equalizer.ι α β)).hom.app _ t1 = (L.map (equalizer.ι α β)).hom.app _ t2 := by
          have e := app_eq (equalizerComparison_comp_π α β L) (op d)
          rw [← e t1, ← e t2, comp_app', comp_app', h]
        obtain ⟨S1, hS1, H1⟩ := locally_generated (equalizer α β) d t1
        obtain ⟨S2, hS2, H2⟩ := locally_generated (equalizer α β) d t2
        refine local_trans (K.intersection_covering hS1 hS2) ?_
        rintro d' f ⟨hf1, hf2⟩
        obtain ⟨c1, w1, y1, h1⟩ := H1 f hf1
        obtain ⟨c2, w2, y2, h2⟩ := H2 f hf2
        have hy : (gen P c1 ((equalizer.ι α β).app _ w1)).hom.app _ y1 =
            (gen P c2 ((equalizer.ι α β).app _ w2)).hom.app _ y2 := by
          rw [← ι_comp_map, ← ι_comp_map, comp_app' (gen _ c1 w1),
            comp_app' (gen _ c2 w2), ← h1, ← h2,
            NatTrans.naturality_apply, NatTrans.naturality_apply, hP]
        obtain ⟨T, hT, HT⟩ := local_span h_prod h_eq P _ _ y1 y2 hy
        refine ⟨T, hT, fun d'' g hg => ?_⟩
        obtain ⟨e, g1, g2, z, hx, hz1, hz2⟩ := HT g hg
        have hw : (equalizer α β).map g1.op w1 = (equalizer α β).map g2.op w2 := by
          apply peq_inj
          rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
          exact hx
        rw [restr_comp, restr_comp, h1, h2, ← NatTrans.naturality_apply,
          ← NatTrans.naturality_apply, ← hz1, ← hz2, ← comp_app', ← comp_app', ← ι_naturality,
          ← ι_naturality, hw]
      · intro d s
        set s0 := (equalizer.ι (L.map α) (L.map β)).hom.app _ s
        have hs0 : (L.map α).hom.app _ s0 = (L.map β).hom.app _ s0 := by
          simp only [s0]
          rw [← comp_app', ← comp_app', equalizer.condition]
        obtain ⟨S, hS, H⟩ := locally_generated P d s0
        refine local_trans hS (fun d' f hf => ?_)
        obtain ⟨c, x, y, hxy⟩ := H f hf
        have h1 : (gen Q c (α.app _ x)).hom.app _ y = (gen Q c (β.app _ x)).hom.app _ y := by
          rw [← ι_comp_map, ← ι_comp_map, comp_app' (gen P c x), comp_app' (gen P c x), ← hxy,
            NatTrans.naturality_apply, NatTrans.naturality_apply, hs0]
        obtain ⟨T, hT, HT⟩ := local_span h_prod h_eq Q (α.app _ x) (β.app _ x) y y h1
        refine local_trans hT (fun d'' g hg => ?_)
        obtain ⟨e, g1, g2, z, hx, hz1, hz2⟩ := HT g hg
        obtain ⟨T', hT', HT'⟩ := equalize_locally h_eq g1 g2 z (hz1.trans hz2.symm)
        refine ⟨T', hT', fun d3 k hk => ?_⟩
        obtain ⟨e', m, z', hm, hz'⟩ := HT' k hk
        have hx' : α.app _ (P.map (m ≫ g1).op x) = β.app _ (P.map (m ≫ g1).op x) := by
          rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
          conv_rhs => rw [hm]
          rw [op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply, hx]
        obtain ⟨w', hw'⟩ := peq_mk α β _ hx'
        refine ⟨(gen (equalizer α β) e' w').hom.app _ z', ?_⟩
        apply equalizer_ext
        have lhs : (equalizer.ι (L.map α) (L.map β)).hom.app _
            ((equalizerComparison α β L).hom.app _ ((gen _ e' w').hom.app _ z')) =
            (gen P e' (P.map (m ≫ g1).op x)).hom.app _ z' := by
          rw [← comp_app', ← comp_app', equalizerComparison_comp_π, ι_comp_map, hw']
        refine lhs.trans ?_
        rw [NatTrans.naturality_apply, restr_comp, restr_comp, hxy, ← NatTrans.naturality_apply,
          ← NatTrans.naturality_apply, ← hz1, ← NatTrans.naturality_apply, ← hz', ← comp_app',
          ← comp_app', ← assoc (u.map m), ← u.map_comp, ← ι_naturality]

  )
  have isIso_terminalComparison := fun [HasTerminal (Sheaf K (Type w))] [HasCoproduct fun c : C => u.obj c]
    (h_cover : Epi (Sigma.desc fun c : C => terminal.from (u.obj c)))
    (h_prod : ∀ (c d : C),
      Epi (Sigma.desc fun p : (Σ e : C, (e ⟶ c) × (e ⟶ d)) =>
        prod.lift (u.map p.2.1) (u.map p.2.2)))  => (show IsIso (terminalComparison (uliftYoneda.{w}.leftKanExtension u)) from by
      apply iso_of_local
      · intro d t1 t2 _
        obtain ⟨S1, hS1, H1⟩ := locally_generated (⊤_ (Cᵒᵖ ⥤ Type w)) d t1
        obtain ⟨S2, hS2, H2⟩ := locally_generated (⊤_ (Cᵒᵖ ⥤ Type w)) d t2
        refine local_trans (K.intersection_covering hS1 hS2) ?_
        rintro d' f ⟨hf1, hf2⟩
        obtain ⟨c1, x1, y1, h1⟩ := H1 f hf1
        obtain ⟨c2, x2, y2, h2⟩ := H2 f hf2
        obtain ⟨T, hT, HT⟩ := pair_locally h_prod y1 y2
        refine ⟨T, hT, fun d'' g hg => ?_⟩
        obtain ⟨e, k1, k2, z, hz1, hz2⟩ := HT g hg
        rw [restr_comp, restr_comp, h1, h2, ← NatTrans.naturality_apply,
          ← NatTrans.naturality_apply, ← hz1, ← hz2, ← comp_app', ← comp_app', ← ι_naturality,
          ← ι_naturality, pterm_eq ((⊤_ (Cᵒᵖ ⥤ Type w)).map k1.op x1)]
      · intro d s
        obtain ⟨S, hS, H⟩ := epi_sigma_locally (fun c : C => terminal.from (u.obj c)) s
        refine ⟨S, hS, fun d' f hf => ?_⟩
        obtain ⟨c, z, -⟩ := H f hf
        exact ⟨(gen _ c (uliftYonedaEquiv.{w} (terminal.from _))).hom.app _ z, sterm_eq _ _⟩

  )
  have isIso_prodComparison := fun
    (h_prod : ∀ (c d : C),
      Epi (Sigma.desc fun p : (Σ e : C, (e ⟶ c) × (e ⟶ d)) =>
        prod.lift (u.map p.2.1) (u.map p.2.2)))
    (h_eq : ∀ {c d : C} (f g : c ⟶ d),
      Epi (Sigma.desc fun p : (Σ e : C, { h : e ⟶ c // h ≫ f = h ≫ g }) =>
        (equalizer.lift (u.map p.2.1) (by rw [← u.map_comp, ← u.map_comp, p.2.2]) :
          u.obj p.1 ⟶ equalizer (u.map f) (u.map g))))
    (P Q : Cᵒᵖ ⥤ Type w)  => (show IsIso (prodComparison (uliftYoneda.{w}.leftKanExtension u) P Q) from by
      set L := uliftYoneda.{w}.leftKanExtension u
      apply iso_of_local
      · intro d t1 t2 h
        have e1 := app_eq (prodComparison_fst L P Q) (op d)
        have e2 := app_eq (prodComparison_snd L P Q) (op d)
        have hP : (L.map prod.fst).hom.app _ t1 = (L.map prod.fst).hom.app _ t2 := by
          rw [← e1 t1, ← e1 t2, comp_app', comp_app', h]
        have hQ : (L.map prod.snd).hom.app _ t1 = (L.map prod.snd).hom.app _ t2 := by
          rw [← e2 t1, ← e2 t2, comp_app', comp_app', h]
        obtain ⟨S1, hS1, H1⟩ := locally_generated (P ⨯ Q) d t1
        obtain ⟨S2, hS2, H2⟩ := locally_generated (P ⨯ Q) d t2
        refine local_trans (K.intersection_covering hS1 hS2) ?_
        rintro d' f ⟨hf1, hf2⟩
        obtain ⟨c1, w1, y1, h1⟩ := H1 f hf1
        obtain ⟨c2, w2, y2, h2⟩ := H2 f hf2
        have hyP : (gen P c1 ((prod.fst : P ⨯ Q ⟶ P).app _ w1)).hom.app _ y1 =
            (gen P c2 ((prod.fst : P ⨯ Q ⟶ P).app _ w2)).hom.app _ y2 := by
          rw [← ι_comp_map, ← ι_comp_map, comp_app' (gen _ c1 w1),
            comp_app' (gen _ c2 w2), ← h1,
            ← h2, NatTrans.naturality_apply, NatTrans.naturality_apply, hP]
        have hyQ : (gen Q c1 ((prod.snd : P ⨯ Q ⟶ Q).app _ w1)).hom.app _ y1 =
            (gen Q c2 ((prod.snd : P ⨯ Q ⟶ Q).app _ w2)).hom.app _ y2 := by
          rw [← ι_comp_map, ← ι_comp_map, comp_app' (gen _ c1 w1),
            comp_app' (gen _ c2 w2), ← h1,
            ← h2, NatTrans.naturality_apply, NatTrans.naturality_apply, hQ]
        obtain ⟨T1, hT1, HT1⟩ := local_span h_prod h_eq P _ _ y1 y2 hyP
        obtain ⟨T2, hT2, HT2⟩ := local_span h_prod h_eq Q _ _ y1 y2 hyQ
        refine local_trans (K.intersection_covering hT1 hT2) ?_
        rintro d'' g ⟨hg1, hg2⟩
        obtain ⟨e, g1, g1', z, hx, hz1, hz1'⟩ := HT1 g hg1
        obtain ⟨e', g2, g2', z', hx', hz2, hz2'⟩ := HT2 g hg2
        obtain ⟨T3, hT3, HT3⟩ := merge h_prod h_eq g1 g2 z z' (hz1.trans hz2.symm)
        refine local_trans hT3 (fun d3 k hk => ?_)
        obtain ⟨e3, k1, k2, z3, hk12, hzk1, hzk2⟩ := HT3 k hk
        have heq3 : (u.map (k1 ≫ g1')).hom.app _ z3 = (u.map (k2 ≫ g2')).hom.app _ z3 := by
          rw [u.map_comp, u.map_comp, comp_app', comp_app', hzk1, hzk2, NatTrans.naturality_apply,
            NatTrans.naturality_apply, hz1', hz2']
        obtain ⟨T4, hT4, HT4⟩ := equalize_locally h_eq (k1 ≫ g1') (k2 ≫ g2') z3 heq3
        refine ⟨T4, hT4, fun d4 m hm => ?_⟩
        obtain ⟨e4, n, z4, hn, hz4⟩ := HT4 m hm
        have key1 : (L.obj (P ⨯ Q)).obj.map (((m ≫ k) ≫ g) ≫ f).op t1 =
            (gen (P ⨯ Q) e4 ((P ⨯ Q).map (n ≫ k1 ≫ g1).op w1)).hom.app _ z4 := by
          rw [ι_naturality, u.map_comp, u.map_comp,
            comp_app' (u.map n ≫ u.map k1 ≫ u.map g1) (gen (P ⨯ Q) c1 w1),
            comp_app' (u.map n) (u.map k1 ≫ u.map g1), comp_app' (u.map k1) (u.map g1),
            restr_comp, restr_comp, restr_comp, h1, ← NatTrans.naturality_apply,
            ← NatTrans.naturality_apply, ← NatTrans.naturality_apply, ← hz1,
            ← NatTrans.naturality_apply, ← hzk1, ← NatTrans.naturality_apply,
            ← NatTrans.naturality_apply, ← hz4]
        have key2 : (L.obj (P ⨯ Q)).obj.map (((m ≫ k) ≫ g) ≫ f).op t2 =
            (gen (P ⨯ Q) e4 ((P ⨯ Q).map (n ≫ k1 ≫ g1').op w2)).hom.app _ z4 := by
          rw [ι_naturality, u.map_comp, u.map_comp,
            comp_app' (u.map n ≫ u.map k1 ≫ u.map g1') (gen (P ⨯ Q) c2 w2),
            comp_app' (u.map n) (u.map k1 ≫ u.map g1'), comp_app' (u.map k1) (u.map g1'),
            restr_comp, restr_comp, restr_comp, h2, ← NatTrans.naturality_apply,
            ← NatTrans.naturality_apply, ← NatTrans.naturality_apply, ← hz1',
            ← NatTrans.naturality_apply, ← hzk1, ← NatTrans.naturality_apply,
            ← NatTrans.naturality_apply, ← hz4]
        have hW : (P ⨯ Q).map (n ≫ k1 ≫ g1).op w1 = (P ⨯ Q).map (n ≫ k1 ≫ g1').op w2 := by
          apply pprod_ext
          · rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
            simp only [op_comp, Functor.map_comp_apply]
            rw [hx]
          · rw [NatTrans.naturality_apply, NatTrans.naturality_apply, hk12, hn]
            simp only [op_comp, Functor.map_comp_apply]
            rw [hx']
        rw [key1, key2, hW]
      · intro d s
        obtain ⟨S1, hS1, H1⟩ := locally_generated P d
          ((prod.fst : L.obj P ⨯ L.obj Q ⟶ _).hom.app _ s)
        obtain ⟨S2, hS2, H2⟩ := locally_generated Q d
          ((prod.snd : L.obj P ⨯ L.obj Q ⟶ _).hom.app _ s)
        refine local_trans (K.intersection_covering hS1 hS2) ?_
        rintro d' f ⟨hf1, hf2⟩
        obtain ⟨c1, x1, y1, h1⟩ := H1 f hf1
        obtain ⟨c2, x2, y2, h2⟩ := H2 f hf2
        obtain ⟨T, hT, HT⟩ := pair_locally h_prod y1 y2
        refine ⟨T, hT, fun d'' k hk => ?_⟩
        obtain ⟨e, k1, k2, z, hz1, hz2⟩ := HT k hk
        obtain ⟨w', hw1, hw2⟩ := pprod_mk (P := P) (Q := Q) (P.map k1.op x1) (Q.map k2.op x2)
        refine ⟨(gen (P ⨯ Q) e w').hom.app _ z, ?_⟩
        apply prod_ext
        · have L1 : (prod.fst : L.obj P ⨯ L.obj Q ⟶ _).hom.app _
              ((prodComparison L P Q).hom.app _ ((gen (P ⨯ Q) e w').hom.app _ z)) =
              (gen P c1 x1).hom.app _ ((u.obj c1).obj.map k.op y1) := by
            rw [← comp_app' (prodComparison L P Q) prod.fst, prodComparison_fst,
              ← comp_app' (gen (P ⨯ Q) e w') (L.map prod.fst), ι_comp_map, hw1, ι_naturality,
              comp_app' (u.map k1) (gen P c1 x1), hz1]
          have R1 : (prod.fst : L.obj P ⨯ L.obj Q ⟶ _).hom.app _
              ((L.obj P ⨯ L.obj Q).obj.map (k ≫ f).op s) =
              (gen P c1 x1).hom.app _ ((u.obj c1).obj.map k.op y1) := by
            rw [NatTrans.naturality_apply, restr_comp, h1, ← NatTrans.naturality_apply]
          exact L1.trans R1.symm
        · have L2 : (prod.snd : L.obj P ⨯ L.obj Q ⟶ _).hom.app _
              ((prodComparison L P Q).hom.app _ ((gen (P ⨯ Q) e w').hom.app _ z)) =
              (gen Q c2 x2).hom.app _ ((u.obj c2).obj.map k.op y2) := by
            rw [← comp_app' (prodComparison L P Q) prod.snd, prodComparison_snd,
              ← comp_app' (gen (P ⨯ Q) e w') (L.map prod.snd), ι_comp_map, hw2, ι_naturality,
              comp_app' (u.map k2) (gen Q c2 x2), hz2]
          have R2 : (prod.snd : L.obj P ⨯ L.obj Q ⟶ _).hom.app _
              ((L.obj P ⨯ L.obj Q).obj.map (k ≫ f).op s) =
              (gen Q c2 x2).hom.app _ ((u.obj c2).obj.map k.op y2) := by
            rw [NatTrans.naturality_apply, restr_comp, h2, ← NatTrans.naturality_apply]
          exact L2.trans R2.symm

  )
  have : PreservesLimitsOfShape (Discrete.{0} PEmpty) L := by
    have := isIso_terminalComparison _h_cover _h_prod
    have : PreservesLimit (Functor.empty.{0} (Cᵒᵖ ⥤ Type w)) L :=
      PreservesTerminal.of_iso_comparison L
    exact preservesLimitsOfShape_pempty_of_preservesTerminal L
  have : PreservesLimitsOfShape (Discrete WalkingPair) L := by
    constructor
    intro F
    have := isIso_prodComparison _h_prod _h_eq (F.obj ⟨WalkingPair.left⟩) (F.obj ⟨WalkingPair.right⟩)
    have : PreservesLimit (pair (F.obj ⟨WalkingPair.left⟩) (F.obj ⟨WalkingPair.right⟩)) L :=
      PreservesLimitPair.of_iso_prod_comparison L _ _
    exact preservesLimit_of_iso_diagram L (diagramIsoPair F).symm
  have : PreservesLimitsOfShape WalkingParallelPair L := by
    constructor
    intro F
    have := isIso_equalizerComparison _h_prod _h_eq (F.map WalkingParallelPairHom.left)
      (F.map WalkingParallelPairHom.right)
    have : PreservesLimit (parallelPair (F.map WalkingParallelPairHom.left)
        (F.map WalkingParallelPairHom.right)) L :=
      PreservesEqualizer.of_iso_comparison L _ _
    exact preservesLimit_of_iso_diagram L (diagramIsoParallelPair F).symm
  have : PreservesFiniteProducts L :=
    PreservesFiniteProducts.of_preserves_binary_and_terminal L
  exact preservesFiniteLimits_of_preservesEqualizers_and_finiteProducts L
